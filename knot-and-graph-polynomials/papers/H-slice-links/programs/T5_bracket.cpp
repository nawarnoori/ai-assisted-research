// Kauffman bracket of a link diagram given as a list of events read upwards.
// Input line: "name k1 a1 k2 a2 ..." with k = u (cup at a), n (cap at a), + or - (crossing of strands a,a+1).
// "+" means that the strand from bottom left to top right is over: A*id + A^-1*(cap,cup).
// Output line: "name lowest c0 c1 ..." = bracket (empty diagram = 1) in powers of A^2 relative to the lowest power of A; integers modulo 2^64.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef unsigned long long ull;
struct P{int lo=0; vector<ull> c;};           // exponents lo, lo+2, lo+4, ...
static void add(P&a,const P&b,int sh){ if(b.c.empty())return; int bl=b.lo+sh;
  if(a.c.empty()){a.lo=bl;a.c=b.c;return;}
  if((a.lo-bl)&1){fprintf(stderr,"parity\n");exit(1);}
  int lo=min(a.lo,bl), hi=max(a.lo+2*(int)a.c.size(),bl+2*(int)b.c.size());
  if(lo<a.lo||hi>a.lo+2*(int)a.c.size()){vector<ull>v((hi-lo)/2,0);copy(a.c.begin(),a.c.end(),v.begin()+(a.lo-lo)/2);a.c.swap(v);a.lo=lo;}
  for(size_t i=0;i<b.c.size();i++)a.c[(bl-a.lo)/2+i]+=b.c[i];}
static P timesd(const P&a){P r; add(r,a,2); add(r,a,-2); for(auto&x:r.c)x=-x; return r;}
typedef string M;                              // partner of each point
typedef unordered_map<M,P> S;
static M cup(const M&m,int i){M r; for(int k=0;k<(int)m.size()+2;k++){ if(k==i)r.push_back(i+1); else if(k==i+1)r.push_back(i); else {int p=m[k<i?k:k-2]; r.push_back(p<i?p:p+2);} } return r;}
static M cap(const M&m0,int i,bool&loop){M m=m0; loop=(m[i]==i+1); if(!loop){int a=m[i],b=m[i+1]; m[a]=b;m[b]=a;}
  M r; for(int k=0;k<(int)m.size();k++)if(k!=i&&k!=i+1){int p=m[k]; r.push_back(p<i?p:p-2);} return r;}
int main(){ string line; while(getline(cin,line)){ istringstream is(line); string name,k; int a; is>>name; S s; P one; one.c={1}; s[M()]=one;
  while(is>>k>>a){ S t; if(k=="u"){for(auto&x:s)t[cup(x.first,a)]=move(x.second);}
    else if(k=="n"){for(auto&x:s){bool l;M m=cap(x.first,a,l); add(t[m],l?timesd(x.second):x.second,0);}}
    else {int e=k=="+"?1:-1; for(auto&x:s){bool l;M m=cup(cap(x.first,a,l),a); add(t[x.first],x.second,e); add(t[m],l?timesd(x.second):x.second,-e);}}
    s.swap(t);}
  P r=s[M()]; cout<<name<<' '<<r.lo; for(ull x:r.c)cout<<' '<<(ll)x; cout<<'\n';} }
