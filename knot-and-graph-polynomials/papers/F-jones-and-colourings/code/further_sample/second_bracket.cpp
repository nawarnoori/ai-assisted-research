// Second program for the further sample of braid words (Remark 5.6 of the paper), written separately from jones_near_minus_one.rs.
// Build: g++ -O2 -DMOD -o second_bracket second_bracket.cpp        Run: ./second_bracket < diagrams
// The diagrams come from closed_braid_diagrams.py.
// Each input line describes a link diagram read from bottom to top:   name : tokens
//   Ui  a cup: two new end points appear at positions i, i+1 (positions count from 1)
//   Ni  a cap: the end points at positions i, i+1 are joined
//   +i or -i  a crossing of the strands at positions i, i+1 (the two signs are the two possible crossings)
// The Kauffman bracket is computed by adding the diagram up event by event; the state is an integer Laurent
// polynomial in A for every crossingless matching of the current end points.  <unknot> = 1.
// The number d + 1 is computed separately, as the dimension of the space of Fox 3-colourings.
// Output (tab separated): name, crossings, components, d, d from the value at e^(i pi/3), level, k, rho, c_0..c_8
// (exact integers, or "big"), lowest exponent of t | coefficients of V up to a unit +-t^(j/2).
#include <bits/stdc++.h>
using namespace std;
typedef __int128 I;
#ifdef MOD   // compile with -DMOD for long diagrams: all coefficients are then taken modulo 3^38 (exact otherwise)
static const I MM=(I)1350851717672992089LL; static inline I red(I x){x%=MM;return x<0?x+MM:x;}
#else
static inline I red(I x){return x;}
#endif
 typedef vector<signed char> M;
struct P{int lo=0; vector<I> c;};               // sum c[i] A^(lo+4i)... stored with step 2 in A
static void add(P&a,const P&b,int sh,int sg){    // a += sg*A^(2 sh)*b ; exponents counted in units of A^2 after a global shift
  if(b.c.empty())return; int lo=b.lo+sh, hi=lo+(int)b.c.size();
  if(a.c.empty()){a.lo=lo;a.c.assign(b.c.size(),0);}
  if(lo<a.lo){a.c.insert(a.c.begin(),a.lo-lo,0);a.lo=lo;}
  if(hi>a.lo+(int)a.c.size())a.c.resize(hi-a.lo,0);
  for(size_t i=0;i<b.c.size();i++)a.c[lo-a.lo+i]=red(a.c[lo-a.lo+i]+sg*b.c[i]);}
struct H{size_t operator()(const M&m)const{size_t h=1469598103934665603ull;for(char x:m){h^=(unsigned char)x;h*=1099511628211ull;}return h;}};
typedef unordered_map<M,P,H> S;
static string str(I x){
#ifdef MOD
if(x>MM/2)x-=MM;   // print the representative of smallest absolute value
#endif
if(x==0)return "0";bool n=x<0;if(n)x=-x;string s;while(x>0){s+=char('0'+(int)(x%10));x/=10;}if(n)s+='-';reverse(s.begin(),s.end());return s;}
static int v3(I x){if(x==0)return 99;int v=0;while(x%3==0){x/=3;v++;}return v;}
static M capm(const M&m,int i,bool&loop){ // join positions i,i+1 (0-based) and remove them
  loop=false; M r=m; if(m[i]==i+1)loop=true; else {r[m[i]]=m[i+1];r[m[i+1]]=m[i];}
  M q;for(int j=0;j<(int)r.size();j++)if(j!=i&&j!=i+1){int v=r[j];q.push_back(v>i+1?v-2:v);}return q;}
static M cupm(const M&m,int i){M q((int)m.size()+2);auto f=[&](int j){return j>=i?j+2:j;};for(int j=0;j<(int)m.size();j++)q[f(j)]=f(m[j]);q[i]=i+1;q[i+1]=i;return q;}
static void loopadd(P&a,const P&b,int sh){add(a,b,sh+1,-1);add(a,b,sh-1,-1);}  // times (-A^2 - A^-2)
int main(){string line;while(getline(cin,line)){if(line.empty()||line[0]=='#')continue;size_t p=line.find(':');string name=line.substr(0,p);
  istringstream is(line.substr(p+1));string w;S st;st[M()].c={1};
  // colourings
  vector<vector<int>> col;int nv=0;vector<vector<int>> eq;
  // components: union-find on arcs
  vector<int> uf;function<int(int)> fd=[&](int a){while(uf[a]!=a)a=uf[a]=uf[uf[a]];return a;};vector<int> arc;
  int cr=0;
  while(is>>w){char ch=w[0];int i=atoi(w.c_str()+1)-1;S nx;
    if(ch=='U'){for(auto&e:st)nx.emplace(cupm(e.first,i),move(e.second));vector<int> v(nv+1,0);v[nv]=1;nv++;col.insert(col.begin()+i,2,v);uf.push_back(uf.size());arc.insert(arc.begin()+i,2,uf.size()-1);}
    else if(ch=='N'){for(auto&e:st){bool l;M q=capm(e.first,i,l);if(l)loopadd(nx[q],e.second,0);else add(nx[q],e.second,0,1);}
      vector<int> d(nv,0);for(size_t j=0;j<col[i].size();j++)d[j]+=col[i][j];for(size_t j=0;j<col[i+1].size();j++)d[j]+=2*col[i+1][j];eq.push_back(d);
      uf[fd(arc[i])]=fd(arc[i+1]);col.erase(col.begin()+i,col.begin()+i+2);arc.erase(arc.begin()+i,arc.begin()+i+2);}
    else {int s=ch=='+'?1:-1;cr++; // A^s * identity + A^-s * turn-back, up to the unit A^s: 1 + A^(-2s) e
      for(auto&e:st){bool l;M q=cupm(capm(e.first,i,l),i);if(l)loopadd(nx[q],e.second,-s);else add(nx[q],e.second,-s,1);}
      for(auto&e:st)add(nx[e.first],e.second,0,1);
      vector<int> a=col[i],b=col[i+1];a.resize(nv,0);b.resize(nv,0);vector<int> r(nv);
      if(s>0){for(int j=0;j<nv;j++)r[j]=(2*a[j]+2*b[j])%3;col[i]=r;col[i+1]=a;}   // new under strand has colour 2*over - under
      else{for(int j=0;j<nv;j++)r[j]=(2*a[j]+2*b[j])%3;col[i]=b;col[i+1]=r;}
      swap(arc[i],arc[i+1]);}
    st.swap(nx);}
  if(st.size()!=1||!st.begin()->first.empty()){printf("%s\tERROR open diagram\n",name.c_str());continue;}
  // rank of equations mod 3
  int rk=0;for(auto&v:eq)v.resize(nv,0);for(int c=0;c<nv;c++){int q=-1;for(size_t r=rk;r<eq.size();r++)if(eq[r][c]%3){q=r;break;}if(q<0)continue;swap(eq[q],eq[rk]);int iv=eq[rk][c]%3;for(int&x:eq[rk])x=x*iv%3;for(size_t r=0;r<eq.size();r++)if((int)r!=rk&&eq[r][c]%3){int f=eq[r][c]%3;for(int j=0;j<nv;j++)eq[r][j]=(eq[r][j]+(3-f)*eq[rk][j])%3;}rk++;}
  int d=nv-rk-1;set<int> cs;for(size_t j=0;j<uf.size();j++)cs.insert(fd(j));
  P b=st.begin()->second; // divide by (-A^2-A^-2), i.e. in y=A^2:  b = -(y+1/y) q
  while(!b.c.empty()&&b.c.back()==0)b.c.pop_back();size_t z=0;while(z<b.c.size()&&b.c[z]==0)z++;b.c.erase(b.c.begin(),b.c.begin()+z);b.lo+=z;
  int n=b.c.size();vector<I> r=b.c,q(max(0,n-2));bool ok=true;for(int i=n-1;i>=2;i--){q[i-2]=red(-r[i]);r[i-2]=red(r[i-2]+q[i-2]);r[i]=0;}if(n<3||r[0]!=0||r[1]!=0)ok=false;
  // q in powers of y; only every second power may occur; t^-1 = y^2 (mirror image has the same level): use T=y^2
  vector<I> a;for(size_t i=0;i<q.size();i++){if(i%2){if(q[i]!=0)ok=false;}else a.push_back(q[i]);}
  if(!ok){printf("%s\tERROR parity or division\n",name.c_str());continue;}
  // value at e^(i pi/3): t^2=t-1
  I u=0,v=0;for(int i=a.size()-1;i>=0;i--){I nu=-v,nvv=u+v;u=red(nu+a[i]);v=red(nvv);}I nm=red(red(u*u)+red(u*v)+red(v*v));int dn=v3(nm);bool pw=true;{I x=nm;while(x!=0&&x%3==0)x/=3;
#ifndef MOD
pw=(x==1);
#endif
}
  // expansion in x=t+1 by repeated synthetic division
  vector<I> e=a;int K=min<int>(a.size(),14);vector<I> cj;for(int j=0;j<K;j++){I rem=0;for(int i=(int)e.size()-1;i>=j;i--){I t=red(e[i]-rem);e[i]=t;rem=t;}cj.push_back(e[j]);}
  int lev=99,k=99;for(size_t j=0;j<cj.size();j++){if(cj[j]==0)continue;int w=v3(cj[j]);lev=min(lev,(int)j+2*w);if(w==0)k=min(k,(int)j);}
  string rho="-";if(d==4){auto m3=[](I x){int m=(int)(x%3);return (m+3)%3;};int uu=m3(cj.size()>2?cj[2]/3:0),ww=m3(cj.size()>4?cj[4]:0),al=(ww-uu+3)%3;rho=al==0?"BAD":to_string(uu*al%3==2?-1:uu*al%3);}
  printf("%s\t%d\t%d\t%d\t%d%s\t%d\t%d\t%s\t",name.c_str(),cr,(int)cs.size(),d,dn,pw?"":"!",lev,k,rho.c_str());
  for(int j=0;j<9;j++)printf("%s%s",j?",":"",j<(int)cj.size()?str(cj[j]).c_str():"0");printf("\t");
  for(size_t i=0;i<a.size();i++)printf("%s%s",i?" ":"",str(a[i]).c_str());printf("\n");}
}
