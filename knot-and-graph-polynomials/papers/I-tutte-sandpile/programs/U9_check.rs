// Independent referee checks of U8 Sections 1-6 (Theorem A). Written from the text only.
// Ring: S = (Z/N)[y]/(y^E) [[x]]/(x^D).  E=1 gives Z/N. Everything in the text is implemented literally.
use std::collections::{HashSet,BTreeMap};
const D:usize=6; const EM:usize=3;
type El=[u64;D*EM]; // index x-degree*EM + y-degree
#[derive(Clone,Copy)] struct Ring{n:u64,e:usize}
struct Rng(u64);
impl Rng{fn next(&mut self)->u64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0.wrapping_mul(0x2545F4914F6CDD1D)>>16}
 fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize}}
const Z:El=[0;D*EM];
impl Ring{
 fn int(&self,k:i64)->El{let mut a=Z;a[0]=k.rem_euclid(self.n as i64) as u64;a}
 fn add(&self,a:&El,b:&El)->El{let mut c=Z;for i in 0..D*EM{c[i]=(a[i]+b[i])%self.n;}c}
 fn neg(&self,a:&El)->El{let mut c=Z;for i in 0..D*EM{c[i]=(self.n-a[i])%self.n;}c}
 fn sub(&self,a:&El,b:&El)->El{self.add(a,&self.neg(b))}
 fn mul(&self,a:&El,b:&El)->El{let mut c=Z;if self.n<1000{for i in 0..D{for j in 0..self.e{let u=a[i*EM+j];if u==0{continue;}for k in 0..D-i{for l in 0..self.e-j{c[(i+k)*EM+j+l]+=u*b[k*EM+l];}}}}for z in c.iter_mut(){*z%=self.n}return c}
  for i in 0..D{for j in 0..self.e{let u=a[i*EM+j];if u==0{continue;}
   for k in 0..D-i{for l in 0..self.e-j{let v=b[k*EM+l];if v!=0{let q=(i+k)*EM+j+l;c[q]=(c[q]+u*v)%self.n;}}}}}c}
 fn x(&self)->El{let mut a=Z;a[EM]=1;a}
 fn t(&self)->El{self.sub(&self.x(),&self.int(1))}
 fn tinv(&self)->El{let mut a=Z;for i in 0..D{a[i*EM]=self.n-1;}a}
 fn tpow(&self,k:i64)->El{let b=if k>=0{self.t()}else{self.tinv()};let mut r=self.int(1);for _ in 0..k.abs(){r=self.mul(&r,&b);}r}
 // inverse of 1+x*w
 fn inv1xw(&self,w:&El)->El{let m=self.neg(&self.mul(&self.x(),w));let mut r=self.int(1);let mut p=r;for _ in 1..D{p=self.mul(&p,&m);r=self.add(&r,&p);}r}
 fn rnd_r(&self,g:&mut Rng)->El{let mut a=Z;for j in 0..self.e{a[j]=g.next()%self.n;}a}
 fn weight(&self,g:&mut Rng)->El{match g.below(10){0|1=>Z,2=>self.int(1),3=>self.int(-1),
   4|5|6=>{let mut a=self.rnd_r(g);let p=if self.n>1000{self.n}else{(2..=self.n).find(|p|self.n%p==0).unwrap()};if p<self.n{a[0]=a[0]/p*p}else if self.e>1{a[0]=0};a} _=>self.rnd_r(g)}}
}
#[derive(Clone,Copy,Debug,PartialEq)] enum Ev{Cup(usize),Cap(usize),Edge(usize)}
use Ev::*;
type Ext=Vec<El>; // basis e_S, S bitmask, bit i-1 for e_i
struct Ops{r:Ring,t:El,rho:El,rhoi:El}
impl Ops{
 fn new(r:Ring)->Ops{if std::env::var("U9_WRONG_RHO").is_ok(){return Ops{r,t:r.t(),rho:r.t(),rhoi:r.tinv()}} Ops{r,t:r.t(),rho:r.neg(&r.t()),rhoi:r.neg(&r.tinv())}}
 fn pw(&self,b:&El,k:u32)->El{let mut a=self.r.int(1);for _ in 0..k{a=self.r.mul(&a,b)}a}
 fn wedge(&self,i:usize,z:&Ext,out:&mut Ext){ // out += e_i ^ z
  for s in 0..z.len(){if z[s]==Z||s>>(i-1)&1==1{continue;}let sg=(s&((1<<(i-1))-1)).count_ones();
   let o=s|1<<(i-1);out[o]=if sg%2==0{self.r.add(&out[o],&z[s])}else{self.r.sub(&out[o],&z[s])};}}
 fn cup(&self,p:usize,z:&Ext)->Ext{let mut y=vec![Z;z.len()*4];
  for s in 0..z.len(){if z[s]==Z{continue;}let lo=s&((1<<(p-1))-1);let hi=s>>(p-1);
   y[lo|hi<<(p+1)]=self.r.mul(&z[s],&self.pw(&self.rho,hi.count_ones()));}
  let mut o=vec![Z;y.len()];self.wedge(p,&y,&mut o);self.wedge(p+1,&y,&mut o);o}
 fn cap(&self,q:usize,z:&Ext)->Ext{let one=self.r.int(1);let mut c=vec![Z;z.len()];
  for s in 0..z.len(){if z[s]==Z{continue;}for (i,f) in [(q,&self.t),(q+1,&one)]{if s>>(i-1)&1==1{
    let sg=(s&((1<<(i-1))-1)).count_ones();let v=self.r.mul(f,&z[s]);let o=s^(1<<(i-1));
    c[o]=if sg%2==0{self.r.add(&c[o],&v)}else{self.r.sub(&c[o],&v)};}}}
  let mut o=vec![Z;z.len()/4];
  for s in 0..c.len(){if c[s]==Z||s>>(q-1)&3!=0{continue;}let lo=s&((1<<(q-1))-1);let hi=s>>(q+1);
   let v=self.r.mul(&c[s],&self.pw(&self.rhoi,hi.count_ones()));let k=lo|hi<<(q-1);o[k]=self.r.add(&o[k],&v);}o}
 fn edge(&self,p:usize,w:&El,z:&Ext)->Ext{let h=self.cup(p,&self.cap(p,z));z.iter().zip(h).map(|(a,b)|self.r.add(a,&self.r.mul(w,&b))).collect()}
 fn run(&self,wd:&[Ev],w:&[El])->Ext{self.run_from(wd,w,{let mut z=vec![Z;2];z[0]=self.r.int(1);z})}
 fn run_from(&self,wd:&[Ev],w:&[El],mut z:Ext)->Ext{let mut k=0;for e in wd{z=match *e{Cup(p)=>self.cup(p,&z),Cap(q)=>self.cap(q,&z),Edge(p)=>{k+=1;self.edge(p,&w[k-1],&z)}}}z}
 // matrix of Lemma 7. eps[k] = subset of {p,p+1} (bits) killed just before b_e of edge k
 fn mat(&self,wd:&[Ev],w:&[El],eps:&[u8])->Vec<Vec<El>>{
  let mu=wd.iter().filter(|e|matches!(e,Cup(_))).count();let mut m=vec![vec![Z;mu];mu];let mut cols:Vec<Vec<El>>=vec![];
  let(mut k,mut i,mut n)=(0,0,1);let r=&self.r;
  for e in wd{match *e{
   Cup(p)=>{for v in cols.iter_mut(){let mut u=vec![Z;n+2];for j in 1..=n{if j<p{u[j-1]=v[j-1]}else{u[j+1]=r.mul(&self.rho,&v[j-1])}}*v=u;}
     n+=2;let mut u=vec![Z;n];u[p-1]=r.int(1);u[p]=r.int(1);cols.push(u);}
   Cap(q)=>{for(c,v) in cols.iter_mut().enumerate(){m[i][c]=r.add(&r.mul(&self.t,&v[q-1]),&v[q]);
      let mut u=vec![Z;n-2];for j in 1..=n{if j<q{u[j-1]=v[j-1]}else if j>q+1{u[j-3]=r.mul(&self.rhoi,&v[j-1])}}*v=u;}i+=1;n-=2;}
   Edge(p)=>{for v in cols.iter_mut(){if eps[k]&1!=0{v[p-1]=Z}if eps[k]&2!=0{v[p]=Z}
      let f=r.mul(&w[k],&r.add(&r.mul(&self.t,&v[p-1]),&v[p]));v[p-1]=r.add(&v[p-1],&f);v[p]=r.add(&v[p],&f);}k+=1;}}}m}
}
fn det(r:&Ring,m:&Vec<Vec<El>>,rows:&[usize],cols:&[usize])->El{ // division-free, subset expansion
 let n=rows.len();let mut dp=vec![Z;1<<n];dp[0]=r.int(1);
 for s in 0..1usize<<n{if dp[s]==Z{continue;}let i=s.count_ones() as usize;if i==n{continue;}
  for j in 0..n{if s>>j&1==0{let a=&m[rows[i]][cols[j]];if *a==Z{continue;}let v=r.mul(&dp[s],a);let sg=(s>>(j+1)).count_ones();
   let o=s|1<<j;dp[o]=if sg%2==0{r.add(&dp[o],&v)}else{r.sub(&dp[o],&v)};}}}dp[(1<<n)-1]}
fn subsets(n:usize,k:usize)->Vec<Vec<usize>>{(0..1usize<<n).filter(|s|s.count_ones() as usize==k).map(|s|(0..n).filter(|i|s>>i&1==1).collect()).collect()}
// ---- finite ring R = (Z/N)[y]/y^E : ideals as sets
fn code(r:&Ring,a:&[u64])->usize{let mut c=0;for j in (0..r.e).rev(){c=c*r.n as usize+a[j] as usize}c}
fn coef(a:&El,j:usize)->[u64;EM]{[a[j*EM],a[j*EM+1],a[j*EM+2]]}
fn ideal(r:&Ring,gens:Vec<[u64;EM]>)->Vec<bool>{let sz=(r.n as usize).pow(r.e as u32);let mut inn=vec![false;sz];inn[0]=true;let mut l=vec![[0u64;EM]];
 for g in gens{for s in 0..r.e{let mut h=[0;EM];for j in s..r.e{h[j]=g[j-s]}
  while !inn[code(r,&h)]{ // adjoin subgroup generated by h
   let base=l.clone();let mut m=h;while !inn[code(r,&m)]{for b in &base{let mut c=[0;EM];for j in 0..r.e{c[j]=(b[j]+m[j])%r.n}if !inn[code(r,&c)]{inn[code(r,&c)]=true;l.push(c)}}
    for j in 0..r.e{m[j]=(m[j]+h[j])%r.n}}}}}inn}
fn delta(r:&Ring,m:&Vec<Vec<El>>,q:i64)->Vec<bool>{let n=m.len();if q<=0{return ideal(r,vec![[1,0,0]])}
 let ss=subsets(n,q as usize);let mut g=HashSet::new();for a in &ss{for b in &ss{g.insert(coef(&det(r,m,a,b),0));}}ideal(r,g.into_iter().collect())}
// ---- graph of a drawing
fn find(u:&mut Vec<usize>,a:usize)->usize{let mut a=a;while u[a]!=a{u[a]=u[u[a]];a=u[a]}a}
struct Info{grey:usize,white:usize,ed:Vec<(usize,usize)>,a:i64,mu:usize}
fn info(wd:&[Ev])->Option<Info>{ // regions without the edges, by gaps
 let mut u=vec![0,1];let mut g=vec![0usize,1];let mut ed=vec![];let mut a=0i64;let mut mu=0;let mut col=vec![0,1];
 for e in wd{match *e{Cup(p)=>{let n=g.len()-1;if p>n+1{return None}let id=u.len();u.push(id);col.push(p%2);let o=g[p-1];g.insert(p,id);g.insert(p+1,o);a-=(p/2)as i64;mu+=1;}
  Cap(q)=>{if q+1>g.len()-1{return None}let(x,y)=(find(&mut u,g[q-1]),find(&mut u,g[q+1]));u[x]=y;g.remove(q);g.remove(q);a+=((q+1)/2)as i64;}
  Edge(p)=>{if p+1>g.len()-1{return None}ed.push((g[p-1],g[p+1]))}}}
 if g.len()!=2{return None}
 let mut names:BTreeMap<usize,usize>=BTreeMap::new();let r0=find(&mut u,0);names.insert(r0,0);let mut wh=0;
 for i in 0..u.len(){if find(&mut u,i)==i{if col[i]==0{let k=names.len();names.entry(i).or_insert(k);}else{wh+=1}}}
 let ed=ed.iter().map(|&(x,y)|(names[&find(&mut u,x)],names[&find(&mut u,y)])).collect();
 Some(Info{grey:names.len(),white:wh,ed,a,mu})}
fn comps(v:usize,ed:&[(usize,usize)],s:usize)->usize{let mut u:Vec<usize>=(0..v).collect();let mut c=v;for(i,&(a,b)) in ed.iter().enumerate(){if s>>i&1==1{let(x,y)=(find(&mut u,a),find(&mut u,b));if x!=y{u[x]=y;c-=1}}}c}
fn numbers(r:&Ring,v:usize,ed:&[(usize,usize)],w:&[El])->BTreeMap<(usize,usize),El>{let mut o=BTreeMap::new();
 for s in 0..1usize<<ed.len(){let c=comps(v,ed,s)-1;let m=s.count_ones() as usize+c+1-v;let mut p=r.int(1);for i in 0..ed.len(){if s>>i&1==1{p=r.mul(&p,&w[i])}}
  let q=o.entry((c,m)).or_insert(Z);*q=r.add(q,&p);}o}
fn lap(r:&Ring,v:usize,ed:&[(usize,usize)],w:&[El])->Vec<Vec<El>>{let mut l=vec![vec![Z;v];v];for(i,&(a,b)) in ed.iter().enumerate(){if a!=b{
  l[a][a]=r.add(&l[a][a],&w[i]);l[b][b]=r.add(&l[b][b],&w[i]);l[a][b]=r.sub(&l[a][b],&w[i]);l[b][a]=r.sub(&l[b][a],&w[i]);}}
 l[1..].iter().map(|z|z[1..].to_vec()).collect()}
#[derive(Default)] struct Stat{draw:u64,p5:u64,det:u64,p9:u64,p8:u64,p8n:u64,thm:u64,thm2:u64,thm4:u64,nontriv:u64,bad:u64,loops:u64,bridges:u64,par:u64,forms:HashSet<(usize,Vec<(usize,usize)>)>}
fn canon(v:usize,ed:&[(usize,usize)])->(usize,Vec<(usize,usize)>){ // rooted at 0
 let mut best:Option<Vec<(usize,usize)>>=None;let mut p:Vec<usize>=(0..v).collect();
 fn rec(k:usize,p:&mut Vec<usize>,ed:&[(usize,usize)],best:&mut Option<Vec<(usize,usize)>>){if k>=p.len(){let mut f:Vec<_>=ed.iter().map(|&(a,b)|(p[a].min(p[b]),p[a].max(p[b]))).collect();f.sort();if best.is_none()||&f<best.as_ref().unwrap(){*best=Some(f)}return;}
  for i in k..p.len(){p.swap(k,i);rec(k+1,p,ed,best);p.swap(k,i);}}
 rec(1,&mut p,ed,&mut best);(v,best.unwrap())}
fn check(o:&Ops,wd:&[Ev],g:&mut Rng,st:&mut Stat,small:bool,dodet:bool)->bool{
 let inf=match info(wd){Some(i)=>i,None=>return false};let r=&o.r;let v=inf.grey;let ne=inf.ed.len();
 if inf.white!=1||comps(v,&inf.ed,(1<<ne)-1)!=1{return false}
 st.draw+=1;for i in 0..ne{let(a,b)=inf.ed[i];if a==b{st.loops+=1}else if comps(v,&inf.ed,((1<<ne)-1)^(1<<i))>1{st.bridges+=1}
  if inf.ed[..i].iter().any(|&(c,d)|a!=b&&((c,d)==(a,b)||(c,d)==(b,a))){st.par+=1}}
 if ne<=4&&v<=5{st.forms.insert(canon(v,&inf.ed));}
 let w:Vec<El>=(0..ne).map(|_|r.weight(g)).collect();let rr=v-1;
 let tt=o.run(wd,&w)[0];let nn=numbers(r,v,&inf.ed,&w);
 let mut f=Z;for(&(c,m),z) in &nn{let mut xp=Z;if c+m<D{xp[(c+m)*EM]=1}f=r.add(&f,&r.mul(z,&r.mul(&r.tpow(-(c as i64)),&xp)));}
 let nb=std::cell::Cell::new(0u64);let bad=|s:&str|{println!("FAIL {} ring Z/{} e={} word {:?} w {:?}",s,r.n,r.e,wd,w.iter().map(|z|coef(z,0)).collect::<Vec<_>>());nb.set(nb.get()+1);};
 if tt!=r.mul(&f,&r.tpow(inf.a+rr as i64)){bad("Prop5")}st.p5+=1;
 let all:Vec<usize>=(0..inf.mu).collect();
 // sign eta of Lemma 7
 let(mut caps,mut s)=(0,0);for e in wd{match e{Cap(_)=>caps+=1,Cup(_)=>s+=caps,_=>{}}}
 let eta=(s+inf.mu*inf.mu.saturating_sub(1)/2)%2;
 if dodet&&(ne<=4||ne==5&&st.draw%8==0){let mut sum=Z;let ye:Vec<El>=w.iter().map(|z|r.mul(&r.x(),&r.mul(z,&r.inv1xw(z)))).collect();
  for k in 0..1usize<<(2*ne){let eps:Vec<u8>=(0..ne).map(|i|(k>>(2*i)&3)as u8).collect();let mut c=r.int(1);
   for i in 0..ne{c=r.mul(&c,&match eps[i]{0=>r.sub(&r.int(1),&ye[i]),3=>r.neg(&ye[i]),_=>ye[i]});}
   if c==Z{continue}sum=r.add(&sum,&r.mul(&c,&det(r,&o.mat(wd,&w,&eps),&all,&all)));}
  if eta==1{sum=r.neg(&sum)}if sum!=tt{bad("DetFormula")}st.det+=1;}
 if small&&inf.mu<=6&&rr<=6{let mut m0=o.mat(wd,&w,&vec![0;ne]);for z in m0.iter_mut().flatten(){for i in EM..D*EM{z[i]=0}}
  // M_0 must be the x=0 part; det() over the constants stays constant
  let l=lap(r,v,&inf.ed,&w);let mx=inf.mu.max(rr);let mut fit=vec![];
  for k in 0..=mx{let a=delta(r,&m0,inf.mu as i64-k as i64);let b=delta(r,&l,rr as i64-k as i64);if a!=b{bad("Prop9")}fit.push(b);}st.p9+=1;
  for j in 0..D.min(mx+1){if 2*j<=mx{let i=&fit[2*j];if !i[code(r,&coef(&tt,j))]{bad("Prop8")}if !i[1%i.len()]{st.p8n+=1}if !i[code(r,&coef(&f,j))]{bad("Prop1")}}}st.p8+=1;
  for(&(c,m),z) in &nn{let k=2*(c+m);if k<=mx{if !fit[k][code(r,&coef(z,0))]{bad("TheoremA")}
    if !fit[k][1]&&c+m>=1{st.nontriv+=1;if *z!=Z{if k==2{st.thm2+=1}else{st.thm4+=1}}}}}st.thm+=1;}
 st.bad+=nb.get();true}
fn rand_walk(g:&mut Rng,len:usize,maxn:usize,bars:bool)->Vec<Ev>{let mut n=1;let mut w=vec![];
 while w.len()<len||n>1{let closing=w.len()>=len;let k=g.below(10);
  if k<3&&n+2<=maxn&&!closing{let p=if bars{2*(1+g.below((n+1)/2))}else{1+g.below(n+1)};w.push(Cup(p));n+=2}
  else if n>=3&&(k<5){let q=if bars{2*(1+g.below((n-1)/2))}else{1+g.below(n-1)};w.push(Cap(q));n-=2}
  else if n>=3{w.push(Edge(2*g.below((n-1)/2)+1))}}w}
fn main(){let mode=std::env::args().nth(1).unwrap();let secs:u64=std::env::args().nth(2).unwrap().parse().unwrap();let t0=std::time::Instant::now();let mut g=Rng(0x9E3779B97F4A7C15^secs);
 let big=Ring{n:2147483647,e:1};
 if mode=="local"{ // Lemma 3 and Lemma 4
  let mut cnt=[0u64;4];let mut bad=0;for r in [big,Ring{n:4,e:1},Ring{n:4,e:3},Ring{n:6,e:1}]{let o=Ops::new(r);
   for n in 1..=6usize{for p in 1..=n+1{for q in 1..=n+1{let z:Ext=(0..1<<n).map(|_|{let mut a=Z;for i in 0..D{for j in 0..r.e{a[i*EM+j]=g.next()%r.n}}a}).collect();
     let l=o.cap(q,&o.cup(p,&z));let(c,rhs)=if q==p{(0,z.iter().map(|a|r.mul(&r.x(),a)).collect::<Ext>())}else if q==p+1{(1,z.iter().map(|a|r.mul(&r.t(),a)).collect())}else if q+1==p{(1,z.clone())}
      else if q>=p+2{(2,o.cup(p,&o.cap(q-2,&z)).iter().map(|a|r.mul(&r.t(),a)).collect())}else{(3,o.cup(p-2,&o.cap(q,&z)).iter().map(|a|r.mul(&r.tinv(),a)).collect())};
     cnt[c]+=1;if l!=rhs{bad+=1;println!("FAIL Lemma3 n{} p{} q{}",n,p,q)}}}}
   }println!("Lemma 3 cases (1..4): {:?}, failures {}",cnt,bad);
  // Lemma 4: all words of cups and caps up to length 10, at most 9 strands, including regions with holes; both on 1 and on e_1
  let o=Ops::new(big);let mut c=0u64;let mut b=0u64;let mut whole=0u64;
  fn rec(o:&Ops,w:&mut Vec<Ev>,n:usize,z:[Ext;2],max:usize,c:&mut u64,b:&mut u64,h:&mut u64){if n==1{let i=info(w).unwrap();let l=(i.grey+i.white-2)as i64;let lw=i.white as i64-1;
     let mut s=o.r.tpow(i.a-lw);for _ in 0..l{s=o.r.mul(&s,&o.r.x())}*c+=1;if lw>0{*h+=1}if z[0]!=vec![s,Z]||z[1]!=vec![Z,s]{*b+=1;println!("FAIL Lemma4 {:?}",w)}}
    if w.len()+(n-1)/2>=max{if n==1||w.len()>=max{return}}
    if n+2<=9&&w.len()+1+(n+1)/2<=max{for p in 1..=n+1{w.push(Cup(p));rec(o,w,n+2,[o.cup(p,&z[0]),o.cup(p,&z[1])],max,c,b,h);w.pop();}}
    if n>=3{for q in 1..n{w.push(Cap(q));rec(o,w,n-2,[o.cap(q,&z[0]),o.cap(q,&z[1])],max,c,b,h);w.pop();}}}
  rec(&o,&mut vec![],1,[vec![o.r.int(1),Z],vec![Z,o.r.int(1)]],8,&mut c,&mut b,&mut whole);
  println!("Lemma 4: all {} words of length <= 8 ({} with white bounded regions), failures {}",c,whole,b);
  // Lemma 7 with random linear maps at arbitrary places (maps applied on all strands)
  let mut k=0;let mut b=0;for _ in 0..4000{let wd:Vec<Ev>=rand_walk(&mut g,8,7,false).into_iter().filter(|e|!matches!(e,Edge(_))).collect();if wd.len()>10{continue}
   let r=[big,Ring{n:4,e:2}][k%2];let o=Ops::new(r);let mu=wd.len()/2;
   // the columns, with random matrices between the events
   let mut z:Ext=vec![r.int(1),Z];let mut n=1;let mut cols:Vec<Vec<El>>=vec![];let mut m=vec![vec![Z;mu];mu];let(mut i,mut s)=(0,0);
   for e in &wd{let a:Vec<Vec<El>>=(0..n).map(|_|(0..n).map(|_|if g.below(3)==0{r.rnd_r(&mut g)}else{Z}).collect()).collect(); // a[j] = image of e_{j+1}
     let mut y=vec![Z;z.len()];for s in 0..z.len(){if z[s]==Z{continue}let mut v=vec![Z;z.len()];v[0]=z[s];for j in (0..n).rev(){if s>>j&1==1{let mut u=vec![Z;z.len()];for l in 0..n{if a[j][l]!=Z{let sc:Ext=v.iter().map(|q|r.mul(q,&a[j][l])).collect();o.wedge(l+1,&sc,&mut u)}}v=u}}for q in 0..y.len(){y[q]=r.add(&y[q],&v[q])}}z=y;
     for c in cols.iter_mut(){let mut u=vec![Z;n];for j in 0..n{for l in 0..n{u[l]=r.add(&u[l],&r.mul(&c[j],&a[j][l]))}}*c=u}
     match *e{Cup(p)=>{z=o.cup(p,&z);for c in cols.iter_mut(){let mut u=vec![Z;n+2];for j in 1..=n{if j<p{u[j-1]=c[j-1]}else{u[j+1]=r.mul(&o.rho,&c[j-1])}}*c=u}n+=2;let mut u=vec![Z;n];u[p-1]=r.int(1);u[p]=r.int(1);cols.push(u);s+=i;}
      Cap(q)=>{z=o.cap(q,&z);for(l,c) in cols.iter_mut().enumerate(){m[i][l]=r.add(&r.mul(&o.t,&c[q-1]),&c[q]);let mut u=vec![Z;n-2];for j in 1..=n{if j<q{u[j-1]=c[j-1]}else if j>q+1{u[j-3]=r.mul(&o.rhoi,&c[j-1])}}*c=u}n-=2;i+=1;}
      _=>{}}}
   let all:Vec<usize>=(0..mu).collect();let mut d=det(&r,&m,&all,&all);if (s+mu*mu.saturating_sub(1)/2)%2==1{d=r.neg(&d)}k+=1;if d!=z[0]{b+=1;println!("FAIL Lemma7 {:?}",wd)}}
  println!("Lemma 7 with random maps between all events: {} words, failures {}",k,b);return;}
 let rings=[Ring{n:4,e:1},Ring{n:8,e:1},Ring{n:9,e:1},Ring{n:25,e:1},Ring{n:4,e:2},Ring{n:2,e:3},Ring{n:3,e:3},Ring{n:4,e:3},Ring{n:12,e:1},Ring{n:9,e:2},Ring{n:5,e:2}];
 let mut st=Stat::default();
 if mode=="exhaust"{let l:usize=std::env::args().nth(3).unwrap().parse().unwrap();let mut words=vec![];
  fn rec(w:&mut Vec<Ev>,n:usize,max:usize,out:&mut Vec<Vec<Ev>>){if n==1{out.push(w.clone())}
   if w.len()+1+(n+1)/2<=max{for p in 1..=n+1{w.push(Cup(p));rec(w,n+2,max,out);w.pop();}}
   if n>=3{if w.len()<max{for q in 1..n{w.push(Cap(q));rec(w,n-2,max,out);w.pop();}}
    if w.len()+1+(n-1)/2<=max{for p in (1..n).step_by(2){w.push(Edge(p));rec(w,n,max,out);w.pop();}}}}
  rec(&mut vec![],1,l,&mut words);println!("words of length <= {}: {}",l,words.len());
  for(i,w) in words.iter().enumerate(){check(&Ops::new(big),w,&mut g,&mut st,false,i%4==0);check(&Ops::new(rings[i%rings.len()]),w,&mut g,&mut st,true,i%4==0);if t0.elapsed().as_secs()>secs{println!("time limit at word {}",i);break}}
 }else if mode=="theorem"{ // Theorem A only, straight from the definition, many weights per graph; no sweep
  let f=std::fs::read_to_string(std::env::args().nth(3).unwrap()).unwrap();let gr:Vec<(usize,Vec<(usize,usize)>)>=f.lines().map(|l|{let q:Vec<&str>=l.split('|').collect();(q[1].trim().parse().unwrap(),q[2].split_whitespace().map(|z|{let(a,b)=z.split_once('-').unwrap();(a.parse().unwrap(),b.parse().unwrap())}).collect())}).filter(|x:&(usize,Vec<(usize,usize)>)|x.0>=4).collect();
  let k5:Vec<(usize,usize)>=(0..5).flat_map(|a|(a+1..5).map(move|b|(a,b))).collect();let mut per:BTreeMap<(u64,usize),[u64;5]>=BTreeMap::new();let mut k5f=0;let mut i=0;
  while t0.elapsed().as_secs()<secs{i+=1;let r=rings[i%rings.len()];let ctl=i%50<rings.len();let(v,ed)=if ctl{(5,k5.clone())}else{gr[g.below(gr.len())].clone()};
   let w:Vec<El>=ed.iter().map(|_|if ctl{let mut a=r.weight(&mut g);for _ in 0..30{if a[0]%5==1{break}a=r.weight(&mut g)}a}else{r.weight(&mut g)}).collect();
   let l=lap(&r,v,&ed,&w);let q=per.entry((r.n,r.e)).or_insert([0;5]);let fit2=delta(&r,&l,v as i64-3);if !ctl{q[0]+=1}if fit2[1]{continue}
   let nn=numbers(&r,v,&ed,&w);let fit4=delta(&r,&l,v as i64-5);
   for(&(c,m),z) in &nn{let j=c+m;if j==0||j>2{continue}let id=if j==1{&fit2}else{&fit4};if id[1]{continue}let ok=id[code(&r,&coef(z,0))];
     if ctl{if !ok{k5f+=1}}else{q[j]+=1;if *z!=Z{q[2+j]+=1}if !ok{st.bad+=1;println!("FAIL TheoremA {:?} {:?}",ed,w)}}}}
  for(k,q) in &per{println!("Z/{}[y]/y^{}: samples {}, pairs with proper ideal: c+m=1 {}, c+m=2 {}; N nonzero: {} / {}",k.0,k.1,q[0],q[1],q[2],q[3],q[4])}
  println!("control K5 violations {}; FAILURES {}",k5f,st.bad);return;
 }else if mode=="file"{let f=std::fs::read_to_string(std::env::args().nth(3).unwrap()).unwrap();let mut seen=0;
  for (i,l) in f.lines().enumerate(){let q:Vec<&str>=l.split('|').collect();let wd:Vec<Ev>=q[0].split_whitespace().map(|z|{let k:usize=z[1..].parse().unwrap();match &z[..1]{"c"=>Cup(k),"k"=>Cap(k),_=>Edge(k)}}).collect();
   let v:usize=q[1].trim().parse().unwrap();let ed:Vec<(usize,usize)>=q[2].split_whitespace().map(|z|{let(a,b)=z.split_once('-').unwrap();(a.parse().unwrap(),b.parse().unwrap())}).collect();
   let inf=info(&wd).unwrap();if inf.grey!=v||inf.white!=1||canon(v,&ed)!=canon(v,&inf.ed){println!("FAIL graph of drawing {}",l);st.bad+=1}
   if !check(&Ops::new(if i%5==0{big}else{rings[g.below(rings.len())]}),&wd,&mut g,&mut st,i%5!=0,true){println!("FAIL rejected {}",l);st.bad+=1}seen+=1;if t0.elapsed().as_secs()>secs{println!("time limit");break}}
  println!("drawings read {}",seen);
 }else{let mut i=0usize;while t0.elapsed().as_secs()<secs{i+=1;let bars=i%2==0;let len=4+g.below(if mode=="random"{13}else{19});let w=rand_walk(&mut g,len,if i%5==0{9}else{7},bars);
   if w.len()>24||w.iter().filter(|e|matches!(e,Edge(_))).count()>11{continue}
   let r=if i%6==1{big}else{rings[g.below(rings.len())]};check(&Ops::new(r),&w,&mut g,&mut st,r.n<1000,i%7<2);}}
 println!("drawings of connected graphs {} (loops {}, bridges {}, parallel edges {})",st.draw,st.loops,st.bridges,st.par);
 println!("Prop 5: {}  determinant formula: {}  Prop 9: {}  Prop 8/1: {} (coefficients with a proper ideal {})",st.p5,st.det,st.p9,st.p8,st.p8n);
 println!("Theorem A: graphs {}, pairs (c,m), c+m>=1, with a proper ideal {}, of these N nonzero: c+m=1 {}, c+m>=2 {}",st.thm,st.nontriv,st.thm2,st.thm4);
 println!("FAILURES {}",st.bad);
 // coverage for Lemma 2: all rooted connected multigraphs with loops, <=4 edges
 let mut all=HashSet::new();for v in 1..=5usize{let mut pr=vec![];for a in 0..v{for b in a..v{pr.push((a,b))}}
  fn rec(k:usize,pr:&Vec<(usize,usize)>,e:&mut Vec<(usize,usize)>,v:usize,all:&mut HashSet<(usize,Vec<(usize,usize)>)>){if comps(v,e,(1<<e.len())-1)==1{all.insert(canon(v,e));}if e.len()==4{return}for i in k..pr.len(){e.push(pr[i]);rec(i,pr,e,v,all);e.pop();}}
  rec(0,&pr,&mut vec![],v,&mut all);}
 println!("rooted connected multigraphs with <=4 edges: {}, occurring as drawings: {}",all.len(),all.iter().filter(|f|st.forms.contains(*f)).count());
 for f in all.iter().filter(|f|!st.forms.contains(*f)).take(5){println!("  not met: {:?}",f)}
}
