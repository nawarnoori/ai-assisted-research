// Used for: test of the rules for skipping cases (Section sec:rules).
// Build and run: g++ -O2 -std=c++20 O_list.cpp.
// Referee O: lists all reduced bipartite circle graphs with rho = r and at least two neighbours at every vertex,
// WITHOUT any of the rules (i) to (vii) of Section 9.6: every connected simple graph H on r+1 points with at most 3r-3
// edges (one for each isomorphism class), every set of pairwise incomparable cuts, no symmetries, no table, no bound on
// the number of cuts, no simplification before the circle test. The test is Naji's system, solved by plain elimination.
// Classes are formed by a true isomorphism test.   g++ -O2 -march=native O_list.cpp -o O_list && ./O_list 4
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<u64> G;
int r,n; long long nodes=0,tests=0,good=0;
bool circle(const G&a){ int m=a.size(); tests++; auto id=[&](int x,int y){return x*m+y;}; const int W=1024; typedef bitset<W> B; if(m*m>=W){puts("too large");exit(1);}
  static vector<B> bas(W); static vector<char> has(W); fill(has.begin(),has.end(),0);
  auto add=[&](initializer_list<int> v,int c){ B e; for(int i:v)e.flip(i+1<W?i:0); if(c)e.flip(W-1); for(int i=e._Find_first();i<W;i=e._Find_first()){ if(i==W-1)return false; if(!has[i]){has[i]=1;bas[i]=e;return true;} e^=bas[i]; } return true; };
  for(int v=0;v<m;v++)for(int w=v+1;w<m;w++){ bool E=a[v]>>w&1; if(E&&!add({id(v,w),id(w,v)},1))return false;
    for(int x=0;x<m;x++)if(x!=v&&x!=w){ bool p=a[x]>>v&1,q=a[x]>>w&1; if(E&&!p&&!q&&!add({id(x,v),id(x,w)},0))return false; if(!E&&p&&q&&!add({id(v,w),id(w,v),id(x,v),id(x,w)},1))return false; } }
  return true; }
vector<u64> colours(const G&a){ int m=a.size(); vector<u64> h(m,1),g(m); for(int t=0;t<6;t++){ for(int i=0;i<m;i++){ u64 z=0; for(int j=0;j<m;j++)if(a[i]>>j&1){u64 y=h[j]*0x9e3779b97f4a7c15ull;y^=y>>29;z+=y*0xbf58476d1ce4e5b9ull;} g[i]=h[i]*31+(z^z>>31); } h=g; } return h; }
bool iso(const G&a,const vector<u64>&ca,const G&b,const vector<u64>&cb){ int m=a.size(); vector<int> im(m,-1); u64 used=0; function<bool(int)> go=[&](int i){ if(i==m)return true; for(int w=0;w<m;w++)if(!(used>>w&1)&&ca[i]==cb[w]){ bool ok=true; for(int u=0;u<i&&ok;u++)ok=(a[i]>>u&1)==(b[w]>>im[u]&1); if(!ok)continue; im[i]=w;used|=1ull<<w; if(go(i+1))return true; used&=~(1ull<<w);} return false;}; return go(0); }
int f(const G&a,u64 l){ if(!l)return 1; int b=0,d=-1; for(u64 m=l;m;m&=m-1){int v=__builtin_ctzll(m),k=__builtin_popcountll(a[v]&l);if(!k)return 0;if(k>d)d=k,b=v;} u64 q=l&~(1ull<<b); return f(a,q)-f(a,q&~a[b]); }
struct C{G a;vector<u64> c;}; map<vector<u64>,vector<C>> cl; map<int,int> hist;
int main(int argc,char**v){ r=atoi(v[1]); n=r+1; vector<pair<int,int>> pr; vector<vector<int>> id(n,vector<int>(n)); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){id[i][j]=id[j][i]=pr.size();pr.push_back({i,j});}
  int P=pr.size(); vector<char> seen(1<<P); int nh=0;
  for(int g=0;g<1<<P;g++){ if(seen[g])continue; vector<int> p(n); iota(p.begin(),p.end(),0); do{int h=0;for(int i=0;i<P;i++)if(g>>i&1)h|=1<<id[p[pr[i].first]][p[pr[i].second]];seen[h]=1;}while(next_permutation(p.begin(),p.end()));
    int k=__builtin_popcount(g); if(k>3*r-3)continue; int co=1; for(int t=0;t<n;t++)for(int i=0;i<P;i++)if(g>>i&1){int m=1<<pr[i].first|1<<pr[i].second;if(co&m)co|=m;} if(co!=(1<<n)-1)continue; nh++;
    vector<u64> cut; for(int s=1;s<1<<r;s++){u64 c=0;int e=0;for(int i=0;i<P;i++)if(g>>i&1){if((s>>pr[i].first^s>>pr[i].second)&1)c|=1ull<<e;e++;}cut.push_back(c);}
    vector<u64> Y; function<void(int)> rec=[&](int from){ for(size_t c=from;c<cut.size();c++){ bool ok=true; for(u64 y:Y)if(!(y&~cut[c])||!(cut[c]&~y)){ok=false;break;} if(!ok)continue; Y.push_back(cut[c]);
        G a(k+Y.size()); for(size_t j=0;j<Y.size();j++){a[k+j]=Y[j];for(int e=0;e<k;e++)if(Y[j]>>e&1)a[e]|=1ull<<(k+j);}
        if(Y.size()<3||circle(a)){ nodes++; bool q=true; for(u64 x:a)if(__builtin_popcountll(x)<2)q=false; for(int x=0;x<k&&q;x++)for(int y=0;y<k;y++)if(x!=y&&!(a[x]&~a[y])){q=false;break;}
          if(q){ vector<u64> b=Y;int rk=0;for(int e=0;e<k;e++){size_t t=rk;while(t<b.size()&&!(b[t]>>e&1))t++;if(t==b.size())continue;swap(b[t],b[rk]);for(size_t j=0;j<b.size();j++)if((int)j!=rk&&(b[j]>>e&1))b[j]^=b[rk];rk++;}
            if(rk==r){ good++; auto co=colours(a);auto key=co;sort(key.begin(),key.end()); auto&L=cl[key]; bool old=false; for(auto&x:L)if(iso(a,co,x.a,x.c)){old=true;break;} if(!old){L.push_back({a,co});hist[abs(f(a,(1ull<<a.size())-1))]++;} } }
          rec(c+1); }
        Y.pop_back(); } }; rec(0); }
  int total=0; for(auto&x:cl)total+=x.second.size(); printf("rank %d: %d graphs H, %lld sets of cuts, %lld tests, %lld graphs that meet the conditions, %d isomorphism classes; by |f|:",r,nh,nodes,tests,good,total); for(auto&x:hist)printf(" %d:%d",x.first,x.second); puts(""); }
