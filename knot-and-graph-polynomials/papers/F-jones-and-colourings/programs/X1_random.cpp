// Observed minima of v_3(c_j) for each d=d_3(L), over all admissible exponents a (multiplication by t^i, 0<=i<=8),
// and test of the bound e(d,j): e(d,0)=d; e(d,j)=max(d-2j+1, [j<f(d)]), f(d)=min(d,ceil(d/2)+2).
// Families: 0 torus links T(n,kn); 1 closed braids with random exponents; 2 products of conjugates of sigma^{+-3}, c^{+-1};
// 3 ring links; 4 connected sums of two links found before (with the lowest levels for their d); 5 with a split circle added; 6 M_j # k T(2,3), j<=5, M_1=T(3,6), M_2=T(5,10), M_3..M_5 ring links.
#include "X1_trace.h"
#include <map>
static const int NC=13; static int f(int d){return min(d,(d+1)/2+2);} static int e(int d,int j){return j==0?d:max(d-2*j+1,j<f(d)?1:0);}
static int d3(int n,const Word&w){ vector<vector<int>>M(n,vector<int>(n,0)); for(int i=0;i<n;i++)M[i][i]=1;
  for(int g:w){int i=abs(g)-1; auto a=M[i],b=M[i+1]; for(int k=0;k<n;k++){ if(g>0){M[i][k]=(2*a[k]-b[k]+3)%3;M[i+1][k]=a[k];} else {M[i][k]=b[k];M[i+1][k]=(2*b[k]-a[k]+3)%3;}}}
  for(int i=0;i<n;i++)M[i][i]=(M[i][i]+2)%3; int r=0;
  for(int c=0;c<n;c++){int p=r;while(p<n&&!M[p][c])p++; if(p==n)continue; swap(M[p],M[r]); int q=M[r][c]; for(int k=0;k<n;k++)M[r][k]=M[r][k]*q%3;
    for(int i=0;i<n;i++)if(i!=r&&M[i][c]){int z=M[i][c];for(int k=0;k<n;k++)M[i][k]=(M[i][k]+(3-z)*M[r][k])%3;} r++;} return n-r-1;}
struct St{vector<int> mn; int lev=999; long cnt=0;}; static map<int,St> S; static map<int,vector<pair<int,Ser>>> pool; static long viol=0, tested=0; static long fam[7];
static void rec(int d,Ser s,int fa,bool keep){ s.resize(NC); tested++; fam[fa]++; St&t=S[d]; if(t.mn.empty())t.mn.assign(NC,99); t.cnt++;
  int lev=999; for(int j=0;j<NC;j++){int v=v3(s[j]); if(v<99)lev=min(lev,2*v+j);} t.lev=min(t.lev,lev);
  Ser u=s,q(NC); D=NC; for(int i=0;i<9;i++){ for(int j=0;j<NC;j++){int v=v3(u[j]); t.mn[j]=min(t.mn[j],v); if(v<min(e(d,j),16)){viol++; }} mulT(u.data(),q.data()); u=q; }
  if(keep){auto&P=pool[d]; P.push_back({lev,s}); if(P.size()>400){stable_sort(P.begin(),P.end(),[](auto&a,auto&b){return a.first<b.first;}); P.resize(150);}} }
static Ser mulS(const Ser&a,const Ser&b){Ser r(NC,0);for(int i=0;i<NC;i++)for(int j=0;i+j<NC;j++)r[i+j]=md(r[i+j]+(int64_t)a[i]*b[j]);return r;}
int main(int c,char**v){ int N=atoi(v[1]); MOD=43046721; /* 3^16 */ mt19937 R(atoi(v[2])); auto run=[&](int n,const Word&w,int fa){D=NC+1; rec(d3(n,w),traceSeries(n,w),fa,true);};
  for(int n=2;n<=9;n++)for(int k=1;k<=(n<=7?6:3);k++)run(n,fullTwist(1,n,k),0);
  int ex[]={1,-1,2,-2,3,-3,3,-3,6,-6,9,4,5};
  for(int q=0;q<N;q++){int n=2+R()%6; Word w; int l=1+R()%(3*n); for(int i=0;i<l;i++){int g=1+R()%(n-1),x=ex[R()%13]; for(int k=0;k<abs(x);k++)w.push_back(x>0?g:-g);} run(n,w,1);}
  for(int q=0;q<N;q++){int n=5+R()%(q%50==0?5:3); Word w; int l=1+R()%n; for(int i=0;i<l;i++){Word g; int m=R()%7; for(int k=0;k<m;k++)g.push_back((1+(int)(R()%(n-1)))*((R()&1)?1:-1)); app(w,g);
      if(R()%2){Word z=fullTwist(1+R()%(n-4),5,2); app(w,(R()&1)?z:inv(z));} else {int s=1+R()%(n-1); if(R()&1)s=-s; for(int k=0;k<3;k++)w.push_back(s);} app(w,inv(g));} run(n,w,2);}
  for(int i=3;i<c;i++){FILE*h=fopen(v[i],"r"); int n,l; if(fscanf(h,"%d %d",&n,&l)!=2)return 1; Word w(l); for(int&g:w)if(fscanf(h,"%d",&g)!=1)return 1; fclose(h); run(n,w,3);}
  for(int q=0;q<20*N;q++){auto a=pool.begin(),b=pool.begin(); advance(a,R()%pool.size()); advance(b,R()%pool.size()); int d=a->first+b->first; if(d>14||a->second.empty()||b->second.empty())continue;
    rec(d,mulS(a->second[R()%a->second.size()].second,b->second[R()%b->second.size()].second),4,false);}
  Ser x(NC,0); x[1]=1; auto P=pool; for(auto&p:P)for(auto&z:p.second)rec(p.first+1,mulS(z.second,x),5,true);
  { vector<Ser> M; for(int m=1;m<=3;m+=1){D=NC+1; M.push_back(m==3?Ser():traceSeries(2*m+1,fullTwist(1,2*m+1,2)));} M.pop_back();
    for(int i=3;i<c;i++){FILE*h=fopen(v[i],"r"); int n,l; if(fscanf(h,"%d %d",&n,&l)!=2)return 1; Word w(l); for(int&g:w)if(fscanf(h,"%d",&g)!=1)return 1; fclose(h); D=NC+1; M.push_back(traceSeries(n,w));}
    D=NC+1; Ser t=traceSeries(2,{1,1,1}); for(size_t m=0;m<M.size();m++){Ser z=M[m]; for(int k=0;2*(int)(m+1)+k<=14;k++){rec(2*(m+1)+k,z,6,false); z=mulS(z,t);} } }
  printf("tested %ld links (families 0-6: %ld %ld %ld %ld %ld %ld %ld); violations of the bound: %ld\n",tested,fam[0],fam[1],fam[2],fam[3],fam[4],fam[5],fam[6],viol);
  puts(" d   links  level f(d) | observed min v_3(c_j), j=0,1,...  (bound e(d,j) in brackets if different; exponents are cut at 16)");
  for(auto&t:S){printf("%2d %7ld %5d %4d |",t.first,t.second.cnt,t.second.lev,f(t.first)); for(int j=0;j<=min(NC-1,f(t.first)+1);j++){int m=t.second.mn[j],b=e(t.first,j); if(m==99)printf(" >=16"); else printf(" %d",m); if(m!=b)printf("[%d]",b);} puts("");}}
