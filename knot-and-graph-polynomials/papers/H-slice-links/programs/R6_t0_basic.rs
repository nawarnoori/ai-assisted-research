include!("R6_core.rs");
fn show(n:&str,d:&[Ev],fl:u32){let f=info(d,fl);let w=w_poly(d,&f);print!("{n}: comps {} ",f.nc);if f.nc==1{print!("a2 {} ",a2(&f.code[0],&f.sign));}
 if f.nc==2{print!("lk {} a3 {} a2s {} {} ",lk(&f,0,1),a3(&f),a2(&f.code[0],&f.sign),a2(&f.code[1],&f.sign));}
 match w{Some(w)=>println!("W={:?} W(-1)={} W(i)={:?} W(omega)={:?}",w,w.at_pm1(-1),w.at_i(),w.at_w()),None=>println!("W not a Laurent polynomial; N={:?} N(i)={:?}",n_poly(d,&f),n_poly(d,&f).at_i())}}
fn main(){
 // is PR prime? Miller-Rabin with several bases
 let (mut q,mut s)=(PR-1,0);while q%2==0{q/=2;s+=1;}
 for b in [2u64,3,5,7,11,13,17,19,23,29,31,37]{let mut x=pw(b,q);let mut ok=x==1||x==PR-1;for _ in 1..s{x=mm(x,x);if x==PR-1{ok=true;}}assert!(ok,"not prime");}
 println!("PR prime, r8={:?}",root8());
 show("unknot",&closure(1,&[]),0);show("trefoil+",&closure(2,&br(&[1,1,1])),0);show("figure eight",&closure(3,&br(&[1,-2,1,-2])),0);
 show("5_1",&closure(2,&br(&[1;5])),0);show("trivial 2",&closure(2,&[]),0);
 show("Hopf",&closure(2,&br(&[1,1])),0);show("Hopf rev",&closure(2,&br(&[1,1])),1);
 for l in 1..6{show(&format!("T(2,{})",2*l),&closure(2,&br(&vec![1;2*l])),0);show(&format!("T(2,{}) reversed",2*l),&closure(2,&br(&vec![1;2*l])),1);}
 show("Whitehead",&closure(3,&br(&[1,-2,1,-2,-2])),0);show("Whitehead mirror",&closure(3,&br(&[-1,2,-1,2,2])),0);
 show("Borromean",&closure(3,&br(&[1,-2,1,-2,1,-2])),0);
 show("paper (a)",&closure(3,&br(&[2,1,1,2,2,1,1,2,1])),0);show("paper (a) rev",&closure(3,&br(&[2,1,1,2,2,1,1,2,1])),1);
 show("paper (b)",&closure(4,&br(&[1,-3,-2,3,1,-2,-3,1,2,2])),0);
 // parallels of the figure eight knot and the trefoil, framing 0
 for (n,k) in [("fig8",closure(3,&br(&[1,-2,1,-2]))),("tref",closure(2,&br(&[1,1,1])))]{
  // long knot: drop the first cup and the last cap (strand 0 open)
  let long:Vec<Ev>=shiftdown(&k);
  for m in 1..5{let d=closure(m,&par0(&long,m));show(&format!("{n} {m} parallels"),&d,0);}}
 // Bing double of the figure eight knot
 let k=shiftdown(&closure(3,&br(&[1,-2,1,-2])));
 let mut d=vec![Cup(0),Cup(2),X(1,1),X(1,1)];d.extend(par0(&k,2));d.extend([X(1,-1),X(1,-1),Cap(0),Cap(0)]);show("Bing double fig8",&d,0);
}
// closure of a braid with strand 0 left open: the outer cup and cap are removed
fn shiftdown(d:&[Ev])->Vec<Ev>{ // closure starts with Cup(0) and ends with Cap(0); removing them leaves the strands 0 and last; the last one is not touched
 d[1..d.len()-1].to_vec()}
