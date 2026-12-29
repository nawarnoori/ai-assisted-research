// Used for: Proposition prop:values, rank 7, program B.
// Build and run: see README.md of the folder code.
// Referee's second program for kappa(r), written from Section 9 of the paper. Command:
//   g++ -O2 -march=native -pthread N_second.cpp -o second && ./second RANK THRESHOLD THREADS OUTFILE [SECONDS]
//   ./second table           prints the table of the 32768 patterns of four cuts, decided by Naji's equations
// Differences from program A (kappa-seven-A): X = E(H) is the LARGER class (at most |X| cuts are chosen); every connected simple
// graph H with r+1 points and at most 3r-3 edges is used, without a planarity test and without joining graphs with the
// same cut space; "not a circle graph" is decided only by Naji's equations; f is computed by deleting vertices.
// Rules used: |f| > kappa(r-1) forces rank r, no vertex with one neighbour, and a reduced graph may be assumed.
// A finished task (H, first cut) is one line "T task nodes seconds"; a graph found is a line "F f nx ny cuts-as-edge-masks".
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
#include <atomic>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
static double now(){ return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

// Naji's equations for the graph with n <= 40 vertices and neighbour masks a. Vertices that cannot matter are removed first.
struct Naji { short par[1600]; char pr[1600]; short num[1600]; typedef bitset<1024> B; B basis[1023]; char has[1023];
  int find(int a,int&p){ p=0; while(par[a]!=a){p^=pr[a];a=par[a];} return a; }
  bool join(int a,int b,int c){ int p,q; a=find(a,p); b=find(b,q); if(a==b)return (p^q)==c; par[a]=b; pr[a]=p^q^c; return true; }
  bool test(const u64*adj,int n0){
    u64 a[64]; memcpy(a,adj,8*n0); u64 left=(1ull<<n0)-1; bool more=true;
    while(more){ more=false; for(int v=0;v<n0;v++)if(left>>v&1){ bool drop=__builtin_popcountll(a[v])<=1; for(int u=0;u<n0&&!drop;u++)if(u!=v&&(left>>u&1)&&a[u]==a[v])drop=true;
        if(drop){ left&=~(1ull<<v); for(int u=0;u<n0;u++)a[u]&=~(1ull<<v); a[v]=0; more=true; } } }
    int id[64],n=0; for(int v=0;v<n0;v++)if(left>>v&1)id[n++]=v; if(n<=5)return true;
    vector<u64> g(n,0); for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(a[id[i]]>>id[j]&1)g[i]|=1ull<<j;
    for(int i=0;i<n*n;i++){par[i]=i;pr[i]=0;num[i]=-1;} memset(has,0,sizeof has);
    auto E=[&](int x,int y){return g[x]>>y&1;};
    for(int v=0;v<n;v++)for(int w=v+1;w<n;w++)if(E(v,w)){ if(!join(v*n+w,w*n+v,1))return false; for(int x=0;x<n;x++)if(x!=v&&x!=w&&!E(x,v)&&!E(x,w)&&!join(x*n+v,x*n+w,0))return false; }
    int cnt=0; for(int v=0;v<n;v++)for(int w=v+1;w<n;w++)if(!E(v,w))for(u64 c=g[v]&g[w];c;c&=c-1){ int x=__builtin_ctzll(c); B e; int rhs=1; 
        for(int q:{v*n+w,w*n+v,x*n+v,x*n+w}){ int p; int r=find(q,p); rhs^=p; if(num[r]<0){num[r]=cnt++; if(cnt>1022){puts("too many unknowns");exit(3);}} e.flip(num[r]); }
        if(rhs)e.flip(1023);
        while(true){ int i=e._Find_first(); if(i==1024)break; if(i==1023)return false; if(has[i])e^=basis[i]; else{has[i]=1;basis[i]=e;break;} } }
    return true; } };

int R,n,THR; vector<pair<int,int>> pairsv; vector<char> table4;
struct H { vector<pair<int,int>> e; vector<u64> cut; vector<pair<int,u128>> first; };
vector<H> hs;
struct W { int len; unsigned char w[84]; };

void makeGraphs(){ n=R+1; vector<vector<int>> id(n,vector<int>(n)); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){id[i][j]=id[j][i]=pairsv.size();pairsv.push_back({i,j});}
  int P=pairsv.size(); vector<vector<int>> perms; vector<int> p(n); iota(p.begin(),p.end(),0); do perms.push_back(p); while(next_permutation(p.begin(),p.end()));
  vector<array<array<unsigned,128>,4>> tab(perms.size());
  for(size_t k=0;k<perms.size();k++)for(int c=0;c<4;c++)for(int m=0;m<128;m++){ unsigned h=0; for(int i=0;i<7;i++)if((m>>i&1)&&7*c+i<P){auto[a,b]=pairsv[7*c+i];h|=1u<<id[perms[k][a]][perms[k][b]];} tab[k][c][m]=h; }
  vector<bool> seen(1u<<P); 
  for(unsigned g=0;g<1u<<P;g++){ if(seen[g])continue; int k=__builtin_popcount(g); if(k<R||k>max(1,3*R-3))continue;
    unsigned comp=1; for(int t=0;t<n;t++)for(int l=0;l<P;l++)if(g>>l&1){auto[a,b]=pairsv[l]; if((comp>>a&1)||(comp>>b&1))comp|=1u<<a|1u<<b;} if(comp!=(1u<<n)-1)continue;
    vector<int> aut; for(size_t q=0;q<perms.size();q++){ unsigned h=tab[q][0][g&127]|tab[q][1][g>>7&127]|tab[q][2][g>>14&127]|tab[q][3][g>>21&127]; seen[h]=true; if(h==g)aut.push_back(q); }
    H x; for(int l=0;l<P;l++)if(g>>l&1)x.e.push_back(pairsv[l]);
    int nc=(1<<R)-1; for(int s=1;s<=nc;s++){u64 c=0;for(size_t i=0;i<x.e.size();i++)if((s>>x.e[i].first^s>>x.e[i].second)&1)c|=1ull<<i;x.cut.push_back(c);}
    u128 done=0; for(int s=1;s<=nc;s++)if(!(done>>(s-1)&1)){ x.first.push_back({s-1,done}); for(int q:aut){int t=0;for(int a=0;a<n;a++)if(s>>a&1)t|=1<<perms[q][a]; if(t>nc)t=((1<<n)-1)^t; done|=(u128)1<<(t-1);} }
    hs.push_back(x); } }

void makeTable(){ table4.assign(1<<15,0); static Naji N; for(int s=0;s<1<<15;s++){ u64 a[64]={0}; int m=4; for(int p=1;p<16;p++)if(s>>(p-1)&1){a[m]=p;for(int i=0;i<4;i++)if(p>>i&1)a[i]|=1ull<<m;m++;} table4[s]=N.test(a,m); } }

int fval(const vector<u64>&a,u64 left){ if(!left)return 1; int best=-1,bd=-1; for(u64 m=left;m;m&=m-1){int v=__builtin_ctzll(m);int d=__builtin_popcountll(a[v]&left); if(!d)return 0; if(d>bd){bd=d;best=v;}}
  if(bd==1)return (__builtin_popcountll(left)/2)&1?-1:1; u64 l=left&~(1ull<<best); return fval(a,l)-fval(a,l&~a[best]); }

struct Search { const H&h; Naji&N; int ne; vector<u128> has; u128 comp[127]; vector<int> xs; long long nodes=0,evals=0,najis=0; int best=0; vector<string> out;
  Search(const H&hh,Naji&nn):h(hh),N(nn){ ne=h.e.size(); int nc=h.cut.size(); has.assign(ne,0); for(int e=0;e<ne;e++)for(int c=0;c<nc;c++)if(h.cut[c]>>e&1)has[e]|=(u128)1<<c;
    for(int a=0;a<nc;a++){comp[a]=0;for(int b=0;b<nc;b++)if((h.cut[a]&~h.cut[b])&&(h.cut[b]&~h.cut[a]))comp[a]|=(u128)1<<b;} }
  static int lo(u128 m){ return (u64)m?__builtin_ctzll((u64)m):64+__builtin_ctzll((u64)(m>>64)); }
  static int pc(u128 m){ return __builtin_popcountll((u64)m)+__builtin_popcountll((u64)(m>>64)); }
  bool four(int i,int j,int k,int l){ u64 A=h.cut[i],B=h.cut[j],C=h.cut[k],D=h.cut[l],e=(1ull<<ne)-1; int s=0; for(int p=1;p<16;p++)if((p&1?A:~A)&(p&2?B:~B)&(p&4?C:~C)&(p&8?D:~D)&e)s|=1<<(p-1); return table4[s]; }
  bool insert(const W&w,int v,u64 t,W&z){ u64 p[85]; p[0]=0; for(int i=0;i<w.len;i++)p[i+1]=p[i]^1ull<<w.w[i];
    for(int i=0;i<=w.len;i++)for(int j=i;j<=w.len;j++)if((p[i]^p[j])==t){ z.len=w.len+2; memcpy(z.w,w.w,i); z.w[i]=v; memcpy(z.w+i+1,w.w+i,j-i); z.w[j+1]=v; memcpy(z.w+j+2,w.w+j,w.len-j); return true; } return false; }
  bool grow(const vector<u64>&a,const vector<int>&ord,size_t k,const W&w,u64 placed,int&steps,W&res){ if(k==ord.size()){res=w;return true;} if(steps--<=0)return false; int v=ord[k]; u64 t=a[v]&placed; u64 p[85]; p[0]=0; for(int i=0;i<w.len;i++)p[i+1]=p[i]^1ull<<w.w[i];
    for(int i=0;i<=w.len;i++)for(int j=i;j<=w.len;j++)if((p[i]^p[j])==t){ W z; z.len=w.len+2; memcpy(z.w,w.w,i); z.w[i]=v; memcpy(z.w+i+1,w.w+i,j-i); z.w[j+1]=v; memcpy(z.w+j+2,w.w+j,w.len-j); if(grow(a,ord,k+1,z,placed|1ull<<v,steps,res))return true; if(steps<=0)return false; } return false; }
  vector<u64> adj(){ vector<u64> a(ne+xs.size(),0); for(size_t i=0;i<xs.size();i++){a[ne+i]=h.cut[xs[i]];for(int e=0;e<ne;e++)if(h.cut[xs[i]]>>e&1)a[e]|=1ull<<(ne+i);} return a; }
  // Is the graph on E(H) and xs a circle graph? w is a chord word without the last cut (length 0: unknown).
  bool circle(const W&w,W&z){ int v=ne+xs.size()-1; if(w.len&&insert(w,v,h.cut[xs.back()],z))return true; auto a=adj(); najis++; if(!N.test(a.data(),v+1))return false;
    vector<int> ord; u64 seen=0; for(int s=0;s<=v;s++)if(!(seen>>s&1)){seen|=1ull<<s;size_t q=ord.size();ord.push_back(s);for(;q<ord.size();q++)for(int u=0;u<=v;u++)if((a[ord[q]]>>u&1)&&!(seen>>u&1)){seen|=1ull<<u;ord.push_back(u);}}
    W e; e.len=0; int steps=300; if(!grow(a,ord,0,e,0,steps,z))z.len=0; return true; }
  // 0: nothing can come of this set; 1: conditions are still open, branch on b; 2: all conditions hold.
  int look(u128 list,u128&b){ u128 ch=0; for(int x:xs)ch|=(u128)1<<x; int room=ne-(int)xs.size(); int size=1000; bool open=false; vector<u128> need;
    for(int p=0;p<ne;p++){ int have=pc(has[p]&ch); if(have<2){ u128 o=has[p]&list; int c=pc(o); if(have+c<2)return 0; open=true; need.push_back(o); if(c<size){size=c;b=o;} }
      for(int q=0;q<ne;q++)if(q!=p){ u128 s=has[p]&~has[q]; if(!(s&ch)){ u128 o=s&list; if(!o)return 0; open=true; int c=pc(o); need.push_back(o); if(c<size){size=c;b=o;} } } }
    int bas[8]={0},rk=0; auto put=[&](u128 m){ for(;m&&rk<R;m&=m-1){int s=lo(m)+1; while(s){int t=__builtin_ctz(s); if(!bas[t]){bas[t]=s;rk++;break;} s^=bas[t];}} }; put(ch); bool full=rk==R; put(list); if(rk<R)return 0;
    if(!open)return full?2:(b=list,1);
    // Open conditions with pairwise disjoint sets of possible cuts need different cuts, and only `room` more fit.
    sort(need.begin(),need.end(),[](u128 x,u128 y){return pc(x)<pc(y);}); u128 used=0; int k=0; for(u128 o:need)if(!(o&used)){used|=o;if(++k>room)return 0;}
    return 1; }
  void rec(u128 cand,const W&w){ nodes++; int d=xs.size(),last=xs[d-1]; u128 list=cand&comp[last],b=0; if(!look(list,b))return;
    for(u128 m=list;m;m&=m-1){ int c=lo(m); bool ok=four(last,c,c,c); for(int i=0;i<d-1&&ok;i++){ if(i==d-2&&d==2)ok=four(xs[i],last,c,c); for(int j=0;j<i&&ok;j++)ok=four(xs[j],xs[i],last,c); } if(!ok)list&=~((u128)1<<c); }
    int st=look(list,b); if(!st)return;
    if(st==2){ evals++; auto a=adj(); int f=fval(a,(1ull<<a.size())-1); best=max(best,abs(f)); if(abs(f)>=THR){ string s="F "+to_string(f)+" "+to_string(ne)+" "+to_string(d); for(int x:xs)s+=" "+to_string(h.cut[x]); out.push_back(s); } b=list; }
    if(d==ne)return;
    u128 rest=list,dummy; for(u128 m=b;m;m&=m-1){ int c=lo(m); if(st==1&&!look(rest,dummy))break; rest&=~((u128)1<<c); xs.push_back(c); W z; if(circle(w,z))rec(rest,z); xs.pop_back(); } }
  void run(int k){ auto[c0,before]=h.first[k]; if(__builtin_popcountll(h.cut[c0])<2)return; u128 all=0; for(size_t c=0;c<h.cut.size();c++)if(__builtin_popcountll(h.cut[c])>=2)all|=(u128)1<<c;
    xs={c0}; W e; e.len=0; W z; circle(e,z); rec(all&~before&~((u128)1<<c0),z); } };

int main(int c,char**v){ makeTable(); if(string(v[1])=="table"){for(char x:table4)putchar('0'+x);puts("");return 0;}
  R=atoi(v[1]); THR=atoi(v[2]); int nt=atoi(v[3]); string file=v[4]; double limit=c>5?atof(v[5]):1e18, t0=now(); makeGraphs();
  vector<pair<int,int>> tasks; for(size_t i=0;i<hs.size();i++)for(size_t k=0;k<hs[i].first.size();k++)tasks.push_back({i,k});
  mt19937 rng(1); shuffle(tasks.begin(),tasks.end(),rng);   // random order, so the first tasks are a random sample
  vector<char> done(tasks.size(),0); { ifstream in(file); string l; while(getline(in,l))if(l[0]=='T'){ istringstream s(l); string q; int t; s>>q>>t; done[t]=1; } }
  fprintf(stderr,"rank %d: %zu graphs H, %zu tasks, set-up %.1f s\n",R,hs.size(),tasks.size(),now()-t0);
  FILE*o=fopen(file.c_str(),"a"); mutex mu; atomic<size_t> next(0); atomic<int> left(0); vector<thread> th;
  for(int t=0;t<nt;t++)th.emplace_back([&]{ auto N=make_unique<Naji>(); while(true){ size_t k=next++; if(k>=tasks.size())break; if(done[k])continue; if(now()-t0>limit){left++;continue;}
      timespec a,b; clock_gettime(CLOCK_THREAD_CPUTIME_ID,&a); Search s(hs[tasks[k].first],*N); s.run(tasks[k].second); clock_gettime(CLOCK_THREAD_CPUTIME_ID,&b);
      lock_guard<mutex> g(mu); for(auto&l:s.out)fprintf(o,"%s\n",l.c_str()); fprintf(o,"T %zu %lld %lld %lld %d %.3f\n",k,s.nodes,s.evals,s.najis,s.best,(b.tv_sec-a.tv_sec)+1e-9*(b.tv_nsec-a.tv_nsec)); fflush(o); } });
  for(auto&t:th)t.join(); fclose(o); fprintf(stderr,"finished, %d tasks left, %.0f s\n",(int)left,now()-t0); }
