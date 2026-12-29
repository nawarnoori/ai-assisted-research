// Jones polynomial of closed braids from the Kauffman bracket in the Temperley-Lieb algebra.
// Input lines: "n w1 w2 ...", letter +i is a positive crossing. Output: "e0 c0 c1 ..." with V = sum c_k s^(e0+k), s=t^(1/2).
use std::collections::HashMap; use std::io::{self,BufRead,Write};
type P=(i32,Vec<i128>); // lowest exponent of A, coefficients in steps of 1
fn add(a:&mut P,b:&P,sh:i32,c:i128){ if b.1.is_empty(){return;} let lo=b.0+sh;
 if a.1.is_empty(){a.0=lo;a.1=vec![0;b.1.len()];}
 if lo<a.0{let d=(a.0-lo) as usize;let mut v=vec![0;d];v.extend_from_slice(&a.1);a.1=v;a.0=lo;}
 let off=(lo-a.0) as usize; if a.1.len()<off+b.1.len(){a.1.resize(off+b.1.len(),0);}
 for (i,x) in b.1.iter().enumerate(){a.1[off+i]=a.1[off+i].checked_add(c.checked_mul(*x).unwrap()).unwrap();}}
fn trim(p:&mut P){ while let Some(&0)=p.1.last(){p.1.pop();} let k=p.1.iter().take_while(|x|**x==0).count(); if k>0{p.1.drain(0..k);p.0+=k as i32;}}
// matching on 2n points: 0..n bottom, n..2n the moving top end
fn main(){let si=io::stdin();let so=io::stdout();let mut o=io::BufWriter::new(so.lock());
 for l in si.lock().lines(){let l=l.unwrap();let v:Vec<i32>=l.split_whitespace().map(|x|x.parse().unwrap()).collect();
  if v.is_empty(){continue;} let n=v[0] as usize;let w=&v[1..];
  let id:Vec<u8>=(0..2*n).map(|i|((i+n)%(2*n)) as u8).collect();
  let mut st:HashMap<Vec<u8>,P>=HashMap::new();st.insert(id,(0,vec![1]));
  for &g in w{let i=g.unsigned_abs() as usize-1;let e=g.signum();let mut nx:HashMap<Vec<u8>,P>=HashMap::new();
   for (m,p) in &st{ add(nx.entry(m.clone()).or_insert((0,vec![])),p,e,1); // identity smoothing: A^e
    let (a,b)=(n+i,n+i+1);let mut q=m.clone();
    if m[a] as usize==b { let t=nx.entry(q).or_insert((0,vec![])); add(t,p,-e+2,-1);add(t,p,-e-2,-1);}
    else{let (x,y)=(m[a] as usize,m[b] as usize);q[x]=y as u8;q[y]=x as u8;q[a]=b as u8;q[b]=a as u8;
     add(nx.entry(q).or_insert((0,vec![])),p,-e,1);}}
   st=nx; for p in st.values_mut(){trim(p);} st.retain(|_,p|!p.1.is_empty());}
  let mut tot:P=(0,vec![]);
  for (m,p) in &st{let mut seen=vec![false;2*n];let mut c=0;
   for s in 0..2*n{if seen[s]{continue;}c+=1;let mut x=s;loop{seen[x]=true;let y=m[x] as usize;seen[y]=true;x=(y+n)%(2*n);if x==s{break;}}}
   let mut q=p.clone();for _ in 1..c{let mut r=(0,vec![]);add(&mut r,&q,2,-1);add(&mut r,&q,-2,-1);q=r;}
   add(&mut tot,&q,0,1);}
  trim(&mut tot);let wr:i32=w.iter().map(|x|x.signum()).sum();
  let sg=if wr.rem_euclid(2)==1{-1}else{1};let lo=tot.0-3*wr; // exponent of A; s=A^-2
  let k=tot.1.len();let hi=lo+k as i32-1; assert!(lo.rem_euclid(2)==0&&hi.rem_euclid(2)==0);
  write!(o,"{}",-hi/2).unwrap();
  let mut j=k as i32-1;while j>=0{write!(o," {}",sg*tot.1[j as usize]).unwrap();if j>=1{assert!(tot.1[j as usize-1]==0);}j-=2;}
  writeln!(o).unwrap();}}
