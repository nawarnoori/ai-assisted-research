// Independent evaluator written by the referee. Input lines: name:ev ev ... with
// ev = u<pos> (cup), n<pos> (cap), p<pos> / m<pos> (crossing; p: the strand going
// from lower left to upper right is over). Arithmetic is modulo 2^64, which is a ring map,
// so all congruences are exact, and values are exact integers when below 2^63.
// Output: name mu cr lk0? then for each nonempty subset W(-1) or "pole".
// With argument "delta" it also prints data on the Alexander polynomial of the double cover.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long i64; typedef unsigned __int128 u128;
struct Ev{char c;int p;};
struct Poly{int lo=0;vector<u64>a;};
static void addto(Poly&x,const Poly&y,int sh,bool neg=false){ if(y.a.empty())return; int lo=y.lo+sh,hi=lo+(int)y.a.size();
 if(x.a.empty()){x.lo=lo;x.a=y.a;if(neg)for(auto&v:x.a)v=-v;return;}
 int L=min(lo,x.lo),H=max(hi,x.lo+(int)x.a.size()); if(L<x.lo){x.a.insert(x.a.begin(),x.lo-L,0);x.lo=L;} if(H>x.lo+(int)x.a.size())x.a.resize(H-x.lo,0);
 for(size_t i=0;i<y.a.size();i++){ if(neg)x.a[lo-x.lo+i]-=y.a[i]; else x.a[lo-x.lo+i]+=y.a[i]; } }
typedef unordered_map<string,Poly> St;
static bool cap(string&m,int p){ // returns true if a loop closes
 int a=m[p],b=m[p+1]; bool loop=(a==p+1); if(!loop){m[a]=b;m[b]=a;} m.erase(p,2); for(auto&c:m)if(c>p)c-=2; return loop;}
static void cup(string&m,int p){ for(auto&c:m)if(c>=p)c+=2; m.insert(p,2,(char)0); m[p]=p+1;m[p+1]=p; }
static void addd(Poly&x,const Poly&y,int sh){ addto(x,y,sh+2,true); addto(x,y,sh-2,true);} 
static Poly bracket(const vector<Ev>&E){ St S; S[""]=Poly{0,{1}};
 for(auto&e:E){ St T; for(auto&kv:S){ string m=kv.first; const Poly&P=kv.second;
   if(e.c=='u'){cup(m,e.p);addto(T[m],P,0);} else if(e.c=='n'){ if(cap(m,e.p))addd(T[m],P,0); else addto(T[m],P,0);} 
   else { int s=e.c=='p'?1:-1; addto(T[m],P,s); bool l=cap(m,e.p); cup(m,e.p); if(l)addd(T[m],P,-s); else addto(T[m],P,-s);} }
  S.swap(T);} return S[""]; }
// strand tracing
struct Tr{ int mu; vector<vector<int>> lab; vector<int> sgn; vector<array<int,2>> cc; vector<vector<char>> dir; bool lk0; };
struct Seg{int comp;int up;};
static bool trace(const vector<Ev>&E, vector<vector<int>>&seg, vector<int>&comp, vector<int>&up,int&mu){
 // seg[t][i] = id of the vertical segment at time t (between events), position i
 seg.assign(1,{}); int id=0; vector<vector<pair<int,int>>> adj; // neighbours, flag 1 = same vertical direction
 auto nw=[&](){adj.push_back({});return id++;}; auto con=[&](int a,int b,int same){adj[a].push_back({b,same});adj[b].push_back({a,same});};
 for(auto&e:E){ auto c=seg.back(); if(e.c=='u'){ if(e.p<0||e.p>(int)c.size())return false; int a=nw(),b=nw(); con(a,b,0); c.insert(c.begin()+e.p,{a,b}); }
  else { if(e.p<0||e.p+1>=(int)c.size())return false; if(e.c=='n'){ con(c[e.p],c[e.p+1],0); c.erase(c.begin()+e.p,c.begin()+e.p+2);} else { int a=nw(),b=nw(); con(c[e.p],b,1); con(c[e.p+1],a,1); c[e.p]=a;c[e.p+1]=b; } }
  seg.push_back(c);} if(!seg.back().empty())return false;
 comp.assign(id,-1); up.assign(id,0); mu=0; for(int s=0;s<id;s++)if(comp[s]<0){ vector<int>q{s};comp[s]=mu;up[s]=1; while(q.size()){int x=q.back();q.pop_back(); for(auto&y:adj[x])if(comp[y.first]<0){comp[y.first]=mu;up[y.first]=y.second?up[x]:-up[x];q.push_back(y.first);} else if(up[y.first]!=(y.second?up[x]:-up[x]))return false;} mu++; }
 return true; }
static bool W(const vector<Ev>&E,int writhe,int mu,i64&val){ Poly P=bracket(E);
 // V*d = (-A^3)^{-w} * P ; W = P*(-1)^w A^{-3w} / d^mu , d = -A^{-2}(A^4+1)
 vector<u64> a=P.a; int lo=P.lo-3*writhe+2*mu; bool neg=((writhe&1)!=0)^((mu&1)!=0);
 for(int r=0;r<mu;r++){ int n=a.size(); if(n<5){ bool z=true; for(auto v:a)z&=(v==0); if(!z)return false;} vector<u64> q(max(0,n-4),0); for(int i=n-1;i>=4;i--){ u64 c=a[i]; q[i-4]=c; a[i]=0; a[i-4]-=c; } for(auto v:a)if(v)return false; a=q; }
 u64 v=0; for(size_t i=0;i<a.size();i++)if(a[i]){ int e=lo+(int)i; if(((e%4)+4)%4){fprintf(stderr,"exponent error\n");exit(1);} if(((e/4)%2)!=0)v-=a[i]; else v+=a[i]; }
 if(neg)v=-v; val=(i64)v; return true; }
// ---- Delta of the infinite cyclic cover of the double branched cover, over F_P
const u64 PR=2305843009213693951ULL; static u64 mul(u64 a,u64 b){u128 x=(u128)a*b;u64 r=(u64)(x&PR)+(u64)(x>>61); if(r>=PR)r-=PR; return r;} static u64 add(u64 a,u64 b){u64 r=a+b;return r>=PR?r-PR:r;} static u64 sub(u64 a,u64 b){return a>=b?a-b:a+PR-b;} static u64 pw(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;} static u64 inv(u64 a){return pw(a,PR-2);} 
static u64 rnd(){static mt19937_64 g(12345);return g()%PR;}
static u64 det(vector<vector<u64>> M){int n=M.size();u64 d=1;for(int c=0;c<n;c++){int p=c;while(p<n&&!M[p][c])p++;if(p==n)return 0;if(p!=c){swap(M[p],M[c]);d=sub(0,d);}d=mul(d,M[c][c]);u64 iv=inv(M[c][c]);for(int r=c+1;r<n;r++)if(M[r][c]){u64 f=mul(M[r][c],iv);for(int k=c;k<n;k++)M[r][k]=sub(M[r][k],mul(f,M[c][k]));}}return d;}
typedef vector<u64> V; static void trim(V&a){while(a.size()&&!a.back())a.pop_back();}
static V pgcd(V a,V b){trim(a);trim(b);while(b.size()){ u64 iv=inv(b.back()); while(a.size()>=b.size()){u64 f=mul(a.back(),iv);int s=a.size()-b.size();for(size_t i=0;i<b.size();i++)a[i+s]=sub(a[i+s],mul(f,b[i]));trim(a);} swap(a,b);} u64 iv=inv(a.back());for(auto&x:a)x=mul(x,iv);return a;}
static bool ratrec(u64 a,i64&n,i64&d){ __int128 r0=PR,r1=a,s0=0,s1=1; while(r1>(1LL<<29)){__int128 q=r0/r1;__int128 t=r0-q*r1;r0=r1;r1=t;t=s0-q*s1;s0=s1;s1=t;} if(s1==0)return false; if(s1<0){s1=-s1;r1=-r1;} if(s1>(1LL<<29))return false; n=(i64)r1;d=(i64)s1;return true;}
static string delta(const vector<Ev>&E,const vector<vector<int>>&seg,i64 vprod,i64 w){
 // arcs: union segments except the under strand at a crossing
 int id=0;for(auto&s:seg)for(int x:s)id=max(id,x+1); vector<int>uf(id);iota(uf.begin(),uf.end(),0);function<int(int)>F=[&](int x){return uf[x]==x?x:uf[x]=F(uf[x]);};
 struct C{int o,i,j;};vector<C>cs; for(size_t t=0;t<E.size();t++){auto&e=E[t]; if(e.c=='u'){uf[F(seg[t+1][e.p])]=F(seg[t+1][e.p+1]);} else if(e.c=='n'){uf[F(seg[t][e.p])]=F(seg[t][e.p+1]);} else {int bl=seg[t][e.p],br=seg[t][e.p+1],tl=seg[t+1][e.p],tr=seg[t+1][e.p+1]; if(e.c=='p'){uf[F(bl)]=F(tr);cs.push_back({bl,br,tl});}else{uf[F(br)]=F(tl);cs.push_back({br,bl,tr});}}}
 map<int,int>ix;for(int x=0;x<id;x++){int r=F(x);if(!ix.count(r)){int k=ix.size();ix[r]=k;}} int n=ix.size(),m=cs.size(); if(n>130)return "skip-size"; for(auto&c:cs){c.o=ix[F(c.o)];c.i=ix[F(c.i)];c.j=ix[F(c.j)];}
 // integer colouring a with a[0]=0
 vector<vector<u64>>M(m,vector<u64>(n,0)); for(int k=0;k<m;k++){M[k][cs[k].o]=add(M[k][cs[k].o],2);M[k][cs[k].i]=sub(M[k][cs[k].i],1);M[k][cs[k].j]=sub(M[k][cs[k].j],1);} 
 vector<int>pc;int r=0;vector<char>isp(n,0);for(int c=1;c<n&&r<m;c++){int p=r;while(p<m&&!M[p][c])p++;if(p==m)continue;swap(M[p],M[r]);u64 iv=inv(M[r][c]);for(auto&x:M[r])x=mul(x,iv);for(int k=0;k<m;k++)if(k!=r&&M[k][c]){u64 f=M[k][c];for(int z=0;z<n;z++)M[k][z]=sub(M[k][z],mul(f,M[r][z]));}pc.push_back(c);isp[c]=1;r++;}
 if(r!=n-2)return "bad-nullity"; int fr=-1;for(int c=1;c<n;c++)if(!isp[c])fr=c; vector<i64>a(n,0),dn(n,1);a[fr]=1;for(int k=0;k<r;k++){if(!ratrec(sub(0,M[k][fr]),a[pc[k]],dn[pc[k]]))return "ratrec";}
 i64 l=1;for(auto x:dn){l=l/__gcd(l,x)*x;if(l>(1LL<<40))return "ratrec";} i64 g=0;for(int k=0;k<n;k++){a[k]=a[k]*(l/dn[k]);g=__gcd(g,llabs(a[k]));}for(auto&x:a)x/=g; for(auto&c:cs)if(2*a[c.o]!=a[c.i]+a[c.j])return "colour-check";
 i64 deg=0;for(auto&c:cs)deg+=llabs(a[c.o]-a[c.i]); if(deg>700)return "skip-degree";
 // relation (1+T^d)e_o - T^d e_i - e_j with d = a_o-a_i ; multiply by T^{-d} if d<0
 int N=n-2; auto rm=[&](int x,int y){vector<vector<u64>>R(x,vector<u64>(y));for(auto&v:R)for(auto&z:v)z=rnd();return R;}; 
 V pol[2]; for(int q=0;q<2;q++){ auto R=rm(N,m),Q=rm(n,N); vector<u64> X,Y; for(i64 t=0;t<=deg;t++){u64 T=t+2; vector<vector<u64>>B(m,vector<u64>(N,0)); for(int k=0;k<m;k++){i64 d=a[cs[k].o]-a[cs[k].i];u64 td=pw(T,llabs(d)); u64 co=add(1,td),ci=sub(0,d>=0?td:1),cj=sub(0,d>=0?1:td); for(int z=0;z<N;z++)B[k][z]=add(add(mul(co,Q[cs[k].o][z]),mul(ci,Q[cs[k].i][z])),mul(cj,Q[cs[k].j][z]));}
   vector<vector<u64>>D(N,vector<u64>(N,0)); for(int x=0;x<N;x++)for(int k=0;k<m;k++){u64 f=R[x][k];for(int z=0;z<N;z++)D[x][z]=add(D[x][z],mul(f,B[k][z]));} X.push_back(T);Y.push_back(det(D)); }
  int K=X.size(); for(int j=1;j<K;j++)for(int i=K-1;i>=j;i--)Y[i]=mul(sub(Y[i],Y[i-1]),inv(sub(X[i],X[i-j]))); V p{Y[K-1]};for(int i=K-2;i>=0;i--){V z(p.size()+1,0);for(size_t k=0;k<p.size();k++){z[k+1]=add(z[k+1],p[k]);z[k]=sub(z[k],mul(p[k],X[i]));}z[0]=add(z[0],Y[i]);p=z;} pol[q]=p; }
 V D=pgcd(pol[0],pol[1]); while(D.size()&&D[0]==0)D.erase(D.begin()); if(D.size()%2==0)return "FAIL-odd-degree"; int h=D.size()/2; 
 u64 m1=0;for(int k=0;k<(int)D.size();k++){if((k-h)%2)m1=sub(m1,D[k]);else m1=add(m1,D[k]);} if(!m1)return "FAIL-delta(-1)=0"; u64 sc=mul(inv(m1),vprod>=0?(u64)vprod:PR-(u64)(-vprod)); 
 vector<i64>c;for(auto x:D){u64 y=mul(x,sc);i64 v=y>PR/2?-(i64)(PR-y):(i64)y;if(llabs(v)>(1LL<<45))return "FAIL-not-integral";c.push_back(v);} for(int k=0;k<=2*h;k++)if(c[k]!=c[2*h-k])return "FAIL-not-symmetric";
 i64 d1=0,d2=0,di=0;for(int k=-h;k<=h;k++){d1+=c[k+h];d2+=c[k+h]*k*k; if(((k%4)+4)%4==0)di+=c[k+h]; if(((k%4)+4)%4==2)di-=c[k+h];} 
 i64 f=d1-6*d2; string s= (llabs(f)==llabs(w))?"L2ok":"FAIL-L2"; s+= (d1&1)?"":" FAIL-even"; bool c32=((w-vprod)%32)==0, c8=((d1-di)%8)==0; s+= c32==c8?" P5ok":" FAIL-P5"; bool triv=(h==0); s+= triv?" D=const":" D-nonconst"; s+= c32?"":" (not mod 32)"; 
 // square test: is D/c a square of a symmetric polynomial over F_P: gcd degree with derivative
 V de;for(size_t k=1;k<D.size();k++)de.push_back(mul(D[k],k)); if(h){V gg=pgcd(D,de); s+=((int)gg.size()-1>=h)?" sq?":" notsq";} s+=" a="+to_string(d1)+","+to_string(di)+",deg"+to_string(h); return s; }
int main(int ac,char**av){ bool dl=ac>1&&string(av[1])=="delta"; int maxsub=99; if(ac>2)maxsub=atoi(av[2]); string line; while(getline(cin,line)){ size_t k=line.find(':'); if(k==string::npos)continue; string nm=line.substr(0,k); stringstream ss(line.substr(k+1)); string t; vector<Ev>E; while(ss>>t)E.push_back({t[0],atoi(t.c_str()+1)}); vector<vector<int>>seg;vector<int>comp,up;int mu; if(!trace(E,seg,comp,up,mu)){printf("%s ERROR\n",nm.c_str());continue;}
  vector<vector<int>>lk(mu,vector<int>(mu,0));int cr=0; for(size_t i=0;i<E.size();i++)if(E[i].c=='p'||E[i].c=='m'){cr++;int a=seg[i][E[i].p],b=seg[i][E[i].p+1];int s=(E[i].c=='p'?1:-1)*up[a]*up[b];lk[comp[a]][comp[b]]+=s;}
  bool z=true;for(int i=0;i<mu;i++)for(int j=0;j<i;j++)z&=(lk[i][j]+lk[j][i]==0); printf("%s %d %d %d",nm.c_str(),mu,cr,(int)z); vector<i64>vals(1<<mu,0);bool poles=false;
  for(int S=1;S<(1<<mu);S++){int sz=__builtin_popcount(S); if(sz>maxsub&&S!=(1<<mu)-1)continue; vector<Ev>G;int wr=0; for(int i=0;i<mu;i++)for(int j=0;j<mu;j++)if((S>>i&1)&&(S>>j&1))wr+=lk[i][j]; for(size_t i=0;i<E.size();i++){auto&sg=E[i].c=='u'?seg[i+1]:seg[i];int p=E[i].p;int q=0;for(int x=0;x<p;x++)q+=(S>>comp[sg[x]])&1; bool A=(S>>comp[sg[p]])&1,B=(S>>comp[sg[p+1]])&1; if(A&&B)G.push_back({E[i].c,q});} i64 v; if(W(G,wr,sz,v)){vals[S]=v;printf(" %d:%lld",S,v);}else{poles=true;printf(" %d:pole",S);} }
  if(dl&&mu==2&&!poles)printf(" | %s",delta(E,seg,vals[1]*vals[2],vals[3]).c_str()); printf("\n"); fflush(stdout);} }
