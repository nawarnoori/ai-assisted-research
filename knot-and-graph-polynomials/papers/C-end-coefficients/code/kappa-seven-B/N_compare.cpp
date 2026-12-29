// Used for: Proposition prop:values, rank 7, program B.
// Build and run: see README.md of the folder code.
// Compares lists of graphs up to isomorphism. Command: g++ -O2 N_compare.cpp -o compare && ./compare RANK FILE...
// FILE is output of "kappa7 plain" (lines "f nx ny [(a, b), ...] ; [cuts] ; word"), of "kappa7 RANK ..." (the same texts
// joined by " | "), or of N_second.cpp (lines "F f nx ny masks").  From every list only the graphs are kept that satisfy
// the conditions of the report: rank of the matrix equal to RANK, every vertex has at least two neighbours, no
// neighbourhood inside another one of the same class. All values of f are kept. A graph is represented by (|f|, code),
// where code is an invariant of 128 bits: for every vertex v, colours are refined eight times starting from v alone.
// Equal graphs have equal codes, so a graph that is really missing from a list can be hidden only by two
// non-isomorphic graphs with one code.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 K;
static u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^x>>31;}
int main(int c,char**v){ int R=atoi(v[1]); vector<map<pair<int,K>,long long>> all;
  for(int q=2;q<c;q++){ ifstream in(v[q]); string l; map<pair<int,K>,long long> S; long long lines=0,kept=0;
    auto graph=[&](int f,vector<u64> cut,int nx){ lines++; int ny=cut.size(),n=nx+ny; vector<u64> a(n,0); for(int j=0;j<ny;j++){a[nx+j]=cut[j];for(int i=0;i<nx;i++)if(cut[j]>>i&1)a[i]|=1ull<<(nx+j);}
      for(u64 x:a)if(__builtin_popcountll(x)<2)return; for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&(i<nx)==(j<nx)&&!(a[i]&~a[j]))return;
      vector<u64> b=cut; int rk=0; for(int i=0;i<nx;i++){size_t p=rk;while(p<b.size()&&!(b[p]>>i&1))p++;if(p==b.size())continue;swap(b[p],b[rk]);for(size_t k=0;k<b.size();k++)if((int)k!=rk&&(b[k]>>i&1))b[k]^=b[rk];rk++;} if(rk!=R)return; kept++;
      vector<u64> each; for(int s=0;s<n;s++){ vector<u64> h(n,1),g(n); h[s]=2; for(int t=0;t<8;t++){for(int i=0;i<n;i++){u64 z=0;for(u64 m=a[i];m;m&=m-1)z+=mix(h[__builtin_ctzll(m)]+77);g[i]=mix(h[i]*3+mix(z));}h=g;} u64 z=0;for(u64 x:h)z+=mix(x+5);each.push_back(z);}
      u64 A=0,B=0; for(u64 x:each){A+=mix(x+11);B+=mix(x^0x9e3779b97f4a7c15ull);} S[{abs(f),((K)A<<64)|B}]++; };
    auto text=[&](const string&t){ istringstream s(t); int f,nx,ny; s>>f>>nx>>ny; size_t p=t.find('['),e=t.find(']'); vector<int> nums; auto numbers=[&](string z){nums.clear();for(char&ch:z)if(!isdigit(ch))ch=' ';istringstream u(z);int x;while(u>>x)nums.push_back(x);};
      numbers(t.substr(p,e-p)); auto ed=nums; size_t p2=t.find('[',e),e2=t.find(']',p2); numbers(t.substr(p2,e2-p2)); vector<u64> cut; for(int s2:nums){u64 m=0;for(int i=0;i<nx;i++)if((s2>>ed[2*i]^s2>>ed[2*i+1])&1)m|=1ull<<i;cut.push_back(m);} graph(f,cut,nx); };
    while(getline(in,l)){ if(l.empty()||l[0]=='#'||l[0]=='T')continue; if(l[0]=='F'){istringstream s(l);string w;int f,nx,ny;s>>w>>f>>nx>>ny;vector<u64> cut(ny);for(auto&x:cut)s>>x;graph(f,cut,nx);}
      else if(l[0]=='r'){size_t p=0;while((p=l.find(" | ",p))!=string::npos){size_t e=l.find(" | ",p+3);text(l.substr(p+3,e==string::npos?e:e-p-3));p+=3;}} else text(l); }
    map<int,int> h; for(auto&x:S)h[x.first.first]++; printf("%s: %lld graphs read, %lld meet the conditions, %zu classes; by |f|:",v[q],lines,kept,S.size()); for(auto&x:h)printf(" %d:%d",x.first,x.second); puts(""); all.push_back(S); }
  for(size_t i=1;i<all.size();i++){ int a=0,b=0; for(auto&x:all[0])a+=!all[i].count(x.first); for(auto&x:all[i])b+=!all[0].count(x.first); printf("%s against %s: %d classes only in the first, %d only in the second\n",v[2],v[i+2],a,b); } }
