// Used for: Section sec:computations, tables of knots and links.
// Build and run: see README.md of the folder code.
// Second referee's own code, 24 Dec 2026.  A drawing is a list of crossings; each crossing is a list of
// four arc labels in cyclic order, and pa[i]=0 or 1 says which pairing is the A opening:
// 0 joins slots (0,1),(2,3); 1 joins slots (0,3),(1,2).
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef array<int,4> X4;
struct Loop{int c,circ,x,y;};
struct Side{int circles; vector<Loop> loops;};
static int part(int way,int s){ return way==0 ? (s^1) : (3-s); }
struct Diagram{
  int n; vector<X4> x; vector<int> pa; vector<array<int,4>> oc,os; // other end of each arc
  void link(){ n=x.size(); map<int,vector<pair<int,int>>> e; for(int i=0;i<n;i++)for(int s=0;s<4;s++)e[x[i][s]].push_back({i,s});
    oc.assign(n,{}); os.assign(n,{}); for(auto&k:e){ if(k.second.size()!=2) {puts("bad arcs");exit(1);} auto a=k.second[0],b=k.second[1];
      oc[a.first][a.second]=b.first; os[a.first][a.second]=b.second; oc[b.first][b.second]=a.first; os[b.first][b.second]=a.second; } }
  Side side(int B)const{ // trace circles of the all-A (B=0) or all-B (B=1) opening
    Side r; r.circles=0; vector<array<int,4>> seen(n,{0,0,0,0}); vector<vector<pair<int,int>>> foot(n);
    for(int i=0;i<n;i++)for(int s=0;s<4;s++) if(!seen[i][s]){ int a=i,b=s,k=0; while(!seen[a][b]){ int p=part(pa[a]^B,b); seen[a][b]=seen[a][p]=1; foot[a].push_back({r.circles,k++}); int na=oc[a][p],nb=os[a][p]; a=na;b=nb;} r.circles++; }
    for(int i=0;i<n;i++) if(foot[i][0].first==foot[i][1].first) r.loops.push_back({i,foot[i][0].first,min(foot[i][0].second,foot[i][1].second),max(foot[i][0].second,foot[i][1].second)});
    return r; }
  int components()const{ vector<array<int,4>> seen(n,{0,0,0,0}); int k=0; for(int i=0;i<n;i++)for(int s=0;s<4;s++) if(!seen[i][s]){k++; int a=i,b=s; while(!seen[a][b]){int p=b^2; seen[a][b]=seen[a][p]=1; int na=oc[a][p],nb=os[a][p]; a=na;b=nb;}} return k; }
};
static bool inter(const Loop&a,const Loop&b){ if(a.circ!=b.circ||a.c==b.c) return false; bool p=a.x<b.x&&b.x<a.y,q=a.x<b.y&&b.y<a.y; return p!=q; }
static vector<unsigned> tab(const vector<Loop>&L){ vector<unsigned> m(L.size(),0); for(size_t i=0;i<L.size();i++)for(size_t j=0;j<L.size();j++) if(inter(L[i],L[j])) m[i]|=1u<<j; return m; }
static int fsum(const vector<unsigned>&m,unsigned live){ // sum of (-1)^|S| over independent S, plain recursion on the lowest vertex
  if(!live) return 1; int v=__builtin_ctz(live); unsigned r=live&~(1u<<v); if(!(m[v]&live)) return 0; return fsum(m,r)-fsum(m,r&~m[v]); }
static int rk(vector<unsigned> r){ int k=0; for(int b=0;b<32;b++){ int p=-1; for(size_t i=k;i<r.size();i++) if(r[i]>>b&1){p=i;break;} if(p<0) continue; swap(r[k],r[p]); for(size_t i=0;i<r.size();i++) if((int)i!=k&&(r[i]>>b&1)) r[i]^=r[k]; k++; } return k; }
static int jointrank(const Side&A,const Side&B){ auto a=tab(A.loops),b=tab(B.loops); int na=a.size(),nb=b.size(); vector<unsigned> m(na+nb,0);
  for(int i=0;i<na;i++) m[i]=a[i]; for(int j=0;j<nb;j++) m[na+j]=b[j]<<na;
  for(int i=0;i<na;i++)for(int j=0;j<nb;j++) if(A.loops[i].c==B.loops[j].c){ m[i]|=1u<<(na+j); m[na+j]|=1u<<i; } return rk(m); }
