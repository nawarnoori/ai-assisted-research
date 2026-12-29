// Paper A uses this for the computation on all closed 3-braids of up to 14 letters (made by a referee). How to run it: see README.md of the paper folder.
// Referee J. Closed 3-braids by the Burau trace. V = t^(e/2) (t + 1/t + tr psi).
// Part A: all freely reduced words of 1..N letters. Part B: normal forms h^d w, w = prod s2^b s1^-a, A+B <= M, |d| <= D,
// where the intermediate claims of the paper's second proof are asserted as well.
// Part C: Stoimenow's list (paper, first proof) on positive words and words L^-1 R in the three band generators.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
using namespace std;
typedef long long ll; const int R=160, Z=80;            // exponents -80..79
struct P{ int c[R]; }; struct M{ P a,b,c,d; };
static void axpy(P&o,const P&p,int f,int s){ for(int i=max(0,-s);i<min(R,R-s);i++) o.c[i+s]+=f*p.c[i]; }
static P zero(){P p; memset(&p,0,sizeof p); return p;}
static M id(){M m; m.a=m.b=m.c=m.d=zero(); m.a.c[Z]=m.d.c[Z]=1; return m;}
// right multiplication by generators. s1=[[-t,1],[0,1]], s2=[[1,0],[t,-t]], S1=[[-1/t,1/t],[0,1]], S2=[[1,0],[1,-1/t]]
static M times(const M&m,int g){ M r; r.a=r.b=r.c=r.d=zero();
 auto col=[&](const P&x,const P&y,P&u,P&v){
  if(g==1){axpy(u,x,-1,1);axpy(v,x,1,0);axpy(v,y,1,0);} if(g==-1){axpy(u,x,-1,-1);axpy(v,x,1,-1);axpy(v,y,1,0);}
  if(g==2){axpy(u,x,1,0);axpy(u,y,1,1);axpy(v,y,-1,1);} if(g==-2){axpy(u,x,1,0);axpy(u,y,1,0);axpy(v,y,-1,-1);} };
 col(m.a,m.b,r.a,r.b); col(m.c,m.d,r.c,r.d); return r;}
static bool jones(const M&m,int e,int d,P&v){ v=zero(); int s=e/2+3*d; axpy(v,m.a,1,s+3*d); axpy(v,m.d,1,s+3*d); v.c[Z+s+1]++; v.c[Z+s-1]++; return true;}
static ll content(P v){ v.c[Z]--; ll g=0; for(int i=0;i<R;i++) if(v.c[i]) g=__gcd(g,(ll)abs(v.c[i])); return g;}   // 0: V=1
static int lo(const P&v){for(int i=0;i<R;i++) if(v.c[i]) return i-Z; return 999;} static int hi(const P&v){for(int i=R-1;i>=0;i--) if(v.c[i]) return i-Z; return -999;}
static void perm(int*p,int g){ g=abs(g); swap(p[g-1],p[g]); }
static bool cyc(int*p){ return p[0]!=0&&p[1]!=1&&p[2]!=2; }
ll words=0,knots=0,ones=0,badc=0;
static void rec(const M&m,int*p,int e,int last,int left){
 for(int g:{1,-1,2,-2}){ if(g==-last) continue; int q[3]={p[0],p[1],p[2]}; perm(q,g); M n=times(m,g); int f=e+(g>0?1:-1); words++;
  if(cyc(q)){ knots++; P v; jones(n,f,0,v); ll c=content(v); if(c==0) ones++; else if(c>1) badc++; }
  if(left>1) rec(n,q,f,g,left-1); } }
#define CHECK(x) if(!(x)){fails++;}
int main(int ac,char**av){ int N=atoi(av[1]),Mx=atoi(av[2]),D=atoi(av[3]),L=atoi(av[4]);
 int p[3]={0,1,2}; rec(id(),p,0,0,N);
 printf("A: %lld reduced words of 1..%d letters, %lld knots, V=1 for %lld, knots with V!=1 and V=1 modulo some m>=2: %lld\n",words,N,knots,ones,badc);
 ll cases=0,fails=0,bad=0,unk=0;
 for(int n=2;n<=Mx;n++) for(unsigned long x=0;x<(1ul<<n);x++){           // letters: bit 1 = s2, bit 0 = s1^-1
   if(!(x&1)|| (x>>(n-1)&1)) continue;                                   // starts with s2, ends with s1^-1
   M m=id(); int q[3]={0,1,2},A=0,B=0; for(int i=0;i<n;i++){int g=(x>>i&1)?2:-1; if(g==2)B++; else A++; m=times(m,g); perm(q,g);} if(!cyc(q)) continue;
   P w; jones(m,B-A,0,w); int E=(B-A)/2;
   if(A>=2&&B>=2){ CHECK(lo(w)==E-A&&hi(w)==E+B&&abs(w.c[Z+E-A])==1&&abs(w.c[Z+E+B])==1) }
   for(int d=-D;d<=D;d++){ P v; jones(m,B-A,d,v); cases++; ll c=content(v); if(c>1) bad++; if(c==0) unk++;
     P u=zero(); axpy(u,w,1,6*d); u.c[Z+E+3*d+1]++;u.c[Z+E+3*d-1]++;u.c[Z+E+6*d+1]--;u.c[Z+E+6*d-1]--; CHECK(memcmp(&u,&v,sizeof u)==0) } }
 printf("B: %lld knots h^d w with A+B<=%d, |d|<=%d: V=1 for %lld, V=1 only modulo some m: %lld, failed claims of the proof: %lld\n",cases,Mx,D,unk,bad,fails);
 // C: bands a1=s1, a2=s2, a3=s2 s1 s2^-1
 ll cc=0,cf=0,n1=0,n2=0,n3=0; int s[16];
 for(int len=2;len<=L;len++) for(int neg=0;neg<=len/2;neg++){ ll tot=1; for(int i=0;i<len;i++) tot*=3;
  for(ll x=0;x<tot;x++){ ll y=x; for(int i=0;i<len;i++){s[i]=y%3;y/=3;} M m=id(); int q[3]={0,1,2};
   auto app=[&](int g){m=times(m,g);perm(q,g);};
   for(int i=0;i<len;i++){ int sg=i<neg?-1:1; if(s[i]==0)app(sg); else if(s[i]==1)app(2*sg); else {app(2);app(sg);app(-2);} }
   if(!cyc(q)) continue; P v; int e=len-2*neg; jones(m,e,0,v); int g=(len-2)/2; cc++;
   if(neg==0){ n1++; if(!(lo(v)==g&&abs(v.c[Z+g])==1)) cf++; }              // positive words: always of minimal genus
   else { // L^-1 R may be reducible: count only how often the listed shape appears
     bool ok = (abs(e)<len-2)? (hi(v)-lo(v)==2*g+2&&abs(v.c[Z+hi(v)])==1&&abs(v.c[Z+lo(v)])==1) : (abs(v.c[Z+(e>0?1:-1)*(3*g+1)])==1);
     n2++; if(ok) n3++; } } }
 // C2: only words L^-1 R whose letters never give the Garside-type product s2 s1: indices stay or move by tau, junction letters differ
 for(int tau:{1,2}){ ll k1=0,k2=0; for(int len=2;len<=L+5;len++) for(int neg=1;neg<=len/2;neg++) for(int a0=0;a0<3;a0++) for(int b0=0;b0<3;b0++) for(int x=0;x<(1<<(len-2));x++){
   int l[20],r[20],b=0; l[0]=a0; for(int i=1;i<neg;i++) l[i]=(l[i-1]+((x>>b++&1)?tau:0))%3; int pos=len-neg; r[0]=b0; for(int i=1;i<pos;i++) r[i]=(r[i-1]+((x>>b++&1)?tau:0))%3;
   if(l[0]==r[0]||l[neg-1]==r[pos-1]) continue; M m=id(); int q[3]={0,1,2}; auto app=[&](int g){m=times(m,g);perm(q,g);};
   auto band=[&](int z,int sg){ if(z==0)app(sg); else if(z==1)app(2*sg); else {app(2);app(sg);app(-2);} };
   for(int i=neg-1;i>=0;i--) band(l[i],-1); for(int i=0;i<pos;i++) band(r[i],1); if(!cyc(q)) continue; P v; int e=len-2*neg; jones(m,e,0,v); int g=(len-2)/2; k1++;
   bool ok=(abs(e)<len-2)?(hi(v)-lo(v)==2*g+2&&abs(v.c[Z+hi(v)])==1&&abs(v.c[Z+lo(v)])==1):(abs(v.c[Z+3*g+1])==1); if(ok) k2++; }
   printf("C2: tau=%d, words L^-1 R in Xu's shape up to %d letters: %lld knots, listed coefficients found %lld\n",tau,L+5,k1,k2); }
 printf("C: %lld band words up to %d letters; positive words %lld, coefficient +-1 at t^g missing %lld times; words L^-1 R %lld, listed shape %lld\n",cc,L,n1,cf,n2,n3);
}
