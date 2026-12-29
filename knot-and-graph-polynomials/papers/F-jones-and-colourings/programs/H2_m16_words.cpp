// M16_search.cpp with report() changed: prints family m d rho Q u word for every link with d=4 (made by a replacement, see H2 report)
// M16: search for a link with d=4 and rho=1.  Own Jones routine, exact modulo 81 and x^7 (x=t+1).
// Basis D~=(-s)^{f(D)}D of the span of planar matchings on 2m points (f = parity of the sum of (q-p-1)/2 over arcs):
//   h_i D~ = x D~ if D has the arc (i,i+1); otherwise D'~ (f=0) or t D'~ (f=1).  sigma_i = 1-h_i, sigma_i^-1 = 1-t^-1 h_i.
// A diagram is (Q, word, u); letters +-i are crossings, letter 100+i is the turn-back tangle at i.  LAST letter acts first.
// usage: search eval            reads lines "P m letters" (plat closure), "B n letters" (closed braid); prints d, c_0..c_6 mod 81
//        search layout         reads lines "m letters"; prints d and rho (0,1,2) of the link L(Q_4, word, u_0) on 2m points
//        search family m seed count [sweep]   prints one line per link with d=4 or d=5:  family m d alpha beta rho hash
//                                      with a 5th argument the conjugating words sweep over all strands, which mixes much better
#include <bits/stdc++.h>
using namespace std; typedef vector<int> W; typedef vector<signed char> Mt; const int E=7, MOD=81; typedef array<int,E> P;
struct Sp{ int m,n; vector<Mt> B; unordered_map<string,int> id; vector<char> f; vector<vector<int>> to;
  static string key(const Mt&a){return string(a.begin(),a.end());}
  void rec(string&s,int h){ if((int)s.size()==n){Mt a(n);vector<int>st;for(int i=0;i<n;i++)if(s[i]=='(')st.push_back(i);else{int j=st.back();st.pop_back();a[i]=j;a[j]=i;}id[key(a)]=B.size();B.push_back(a);return;}
    if(h<n-(int)s.size()){s.push_back('(');rec(s,h+1);s.pop_back();} if(h){s.push_back(')');rec(s,h-1);s.pop_back();}}
  Sp(int m_):m(m_),n(2*m_){string s;rec(s,0);size_t N=B.size();f.resize(N);for(size_t p=0;p<N;p++){int g=0;for(int i=0;i<n;i++)if(B[p][i]>i)g+=(B[p][i]-i-1)/2;f[p]=g&1;}
    to.assign(n-1,vector<int>(N));for(int i=0;i+1<n;i++)for(size_t p=0;p<N;p++){Mt b=B[p];if(b[i]!=i+1){int u=b[i],w=b[i+1];b[u]=w;b[w]=u;b[i]=i+1;b[i+1]=i;}to[i][p]=id[key(b)];}}
};
map<int,Sp*> cache; Sp&sp(int m){auto&p=cache[m];if(!p)p=new Sp(m);return *p;}
void mulx(P&a){for(int k=E-1;k;k--)a[k]=a[k-1];a[0]=0;} void mult(P&a){for(int k=E-1;k>=0;k--)a[k]=((k?a[k-1]:0)-a[k]+MOD)%MOD;} void divt(P&a){int s=0;for(int k=0;k<E;k++){s=(s+a[k])%MOD;a[k]=(MOD-s)%MOD;}}
int loops(const Mt&a,const Mt&b){int c=0,n=a.size();vector<char>s(n);for(int i=0;i<n;i++)if(!s[i]){c++;int j=i;do{s[j]=1;j=a[j];s[j]=1;j=b[j];}while(j!=i);}return c;}
P jones(const Mt&Q,const W&w,const Mt&u){ Sp&S=sp(Q.size()/2);size_t N=S.B.size();vector<P> v(N,P{}),h(N);v[S.id[Sp::key(u)]][0]=1;
  for(size_t z=w.size();z--;){int l=w[z];bool cup=l>=100;int i=(cup?l-100:abs(l))-1;for(auto&a:h)a=P{};
    for(size_t q=0;q<N;q++){P a=v[q];bool any=false;for(int c:a)any|=c!=0;if(!any)continue;int r=S.to[i][q];if(r==(int)q)mulx(a);else if(S.f[q])mult(a);if(!cup&&l<0)divt(a);for(int k=0;k<E;k++)h[r][k]+=a[k];}
    for(size_t q=0;q<N;q++)for(int k=0;k<E;k++)v[q][k]=cup?h[q][k]%MOD:(v[q][k]+MOD*64-h[q][k])%MOD;}
  P r{};int e0=99;map<int,P> acc; for(size_t q=0;q<N;q++){bool any=false;for(int c:v[q])any|=c!=0;int c=loops(Q,S.B[q])-1,e=S.f[q]-c;if(e0==99)e0=e;if((e-e0)%2)abort();if(!any)continue;P&a=acc[(e-e0)/2];for(int k=c;k<E;k++)a[k]=(a[k]+v[q][k-c])%MOD;}
  for(auto&z:acc){P a=z.second;for(int j=0;j<z.first;j++)mult(a);for(int j=0;j>z.first;j--)divt(a);for(int k=0;k<E;k++)r[k]=(r[k]+a[k])%MOD;} return r;}
int colours(const Mt&Q,const W&w,const Mt&u){ int n=Q.size(),nv=n/2;for(int l:w)nv+=l>=100;vector<vector<int>>y(n,vector<int>(nv)),eq;int v=0;for(int i=0;i<n;i++)if(u[i]>i){y[i][v]=y[u[i]][v]=1;v++;}
  auto diff=[&](vector<int>a,const vector<int>&b){for(int k=0;k<nv;k++)a[k]=(a[k]+2*b[k])%3;return a;};
  for(size_t z=w.size();z--;){int l=w[z];if(l>=100){int i=l-101;eq.push_back(diff(y[i],y[i+1]));fill(y[i].begin(),y[i].end(),0);y[i][v++]=1;y[i+1]=y[i];continue;}int i=abs(l)-1;auto a=y[i],b=y[i+1];for(int k=0;k<nv;k++)if(l>0){y[i][k]=(2*a[k]+2*b[k])%3;y[i+1][k]=a[k];}else{y[i][k]=b[k];y[i+1][k]=(2*b[k]+2*a[k])%3;}}
  for(int i=0;i<n;i++)if(Q[i]>i)eq.push_back(diff(y[i],y[Q[i]]));
  int r=0;for(int c=0;c<nv;c++){int p=r;while(p<(int)eq.size()&&!eq[p][c])p++;if(p==(int)eq.size())continue;swap(eq[p],eq[r]);for(int q=r+1;q<(int)eq.size();q++)while(eq[q][c])for(int k=0;k<nv;k++)eq[q][k]=(eq[q][k]+eq[r][k])%3;r++;}return nv-r-1;}
size_t hashof(P a){ P best=a;bool first=true;for(int s=0;s<2;s++){for(int k=0;k<486;k++){if(first||a<best){best=a;first=false;}mult(a);}for(int&c:a)c=(MOD-c)%MOD;}size_t h=0;for(int c:best)h=h*1000003+c+1;return h;}
mt19937_64 rng; int R(int k){return rng()%k;}
W inv(W w){reverse(w.begin(),w.end());for(int&l:w)l=-l;return w;} void app(W&a,const W&b){a.insert(a.end(),b.begin(),b.end());}
W rw(int n,int len){W w;while(len--)w.push_back((R(2)?1:-1)*(1+R(n-1)));return w;}
W chen(int s){W w;for(int i=0;i<10;i++)for(int j=1;j<=4;j++)w.push_back(j+s);if(R(2))w=inv(w);return w;}
bool sweeps=false; W sw(int n){W w;for(int z=2+R(4);z--;)for(int i=1;i<n;i++)if(R(5))w.push_back((R(2)?1:-1)*(z%2?i:n-i));return w;}
W nu(int n,int fac){W r;while(fac--){W w=sweeps?sw(n):rw(n,R(3*n)),b;b=w;if(R(5)){app(b,chen(R(n-4)));}else{int i=1+R(n-1);if(R(2))i=-i;app(b,{i,i,i});}app(b,inv(w));app(r,b);}return r;}
Mt rainbow(int n){Mt a(2*n);for(int i=0;i<2*n;i++)a[i]=2*n-1-i;return a;}
void report(const char*fam,int m,const Mt&Q,const W&w,const Mt&u){int d=colours(Q,w,u);if(d!=4&&d!=5)return;P c=jones(Q,w,u);int al,be;bool ok;
  if(d==4){be=c[2]/3%3;al=((c[4]-be)%3+3)%3;ok=c[0]%81==0&&c[1]%27==0&&c[2]%3==0&&c[3]%3==0&&al;} else {be=c[3]/3%3;al=((c[5]-be)%3+3)%3;ok=c[1]%81==0&&c[0]==0&&c[2]%9==0&&c[3]%3==0&&c[4]%3==0&&al;}
  int rho=al?be*al%3:9;if(rho==2)rho=-1;if(d==4){printf("%s %d %d %d Q",fam,m,d,rho);for(int q:Q)printf(" %d",q);printf(" u");for(int q:u)printf(" %d",q);printf(" w");for(int l:w)printf(" %d",l);puts("");}
  if((d==4&&rho==1)||!ok){printf("FOUND %s m=%d d=%d Q:",fam,m,d);for(int q:Q)printf(" %d",q);printf(" u:");for(int q:u)printf(" %d",q);printf(" w:");for(int l:w)printf(" %d",l);puts("");}fflush(stdout);}
int main(int c,char**a){ string f=a[1]; if(f=="eval"){string line;while(getline(cin,line)){stringstream s(line);char ty;int n,x;if(!(s>>ty>>n))continue;W w;while(s>>x)w.push_back(x);Mt u;if(ty=='B')u=rainbow(n);else{u.resize(2*n);for(int i=0;i<2*n;i++)u[i]=i^1;}P r=jones(u,w,u);printf("%c %d %d",ty,n,colours(u,w,u));for(int z:r)printf(" %d",z);puts("");}return 0;}
  if(f=="layout"){string line;while(getline(cin,line)){stringstream s(line);int m,x;if(!(s>>m))continue;W w;while(s>>x)w.push_back(x);int n=2*m,k=m-4;Mt u(n),Q(n);for(int i=0;i<n;i++)u[i]=Q[i]=i^1;if(k>1){Q[0]=2*k-1;Q[2*k-1]=0;for(int i=1;i<2*k-1;i+=2){Q[i]=i+1;Q[i+1]=i;}}
    P c=jones(Q,w,u);int be=c[2]/3%3,al=((c[4]-be)%3+3)%3;printf("%d %d\n",colours(Q,w,u),(be*al)%3);}return 0;}
  int m=atoi(a[2]);rng.seed(atoll(a[3])*1000+m);int cnt=atoi(a[4]);sweeps=c>5;
  while(cnt--){
    if(f=="plat"){ // <Q_d| nu u_0>, d=4 or 5
      int n=2*m,d=(m>5&&R(4)==0)?5:4,k=m-d;Mt u(n),Q(n);for(int i=0;i<n;i++)u[i]=Q[i]=i^1;if(k>1){Q[0]=2*k-1;Q[2*k-1]=0;for(int i=1;i<2*k-1;i+=2){Q[i]=i+1;Q[i+1]=i;}}report("plat",m,Q,nu(n,1+R(5)),u);}
    else if(f=="braid"){ // closure of nu*w on m strands, w conjugate of a braid whose closure has d=4 or 5
      W w=nu(m,1+R(5));int d=R(3)?4:5;W z=rw(m,R(12)),y;vector<int>g(m-1);iota(g.begin(),g.end(),1);shuffle(g.begin(),g.end(),rng);y=z;for(int i=0;i<m-1-d;i++)y.push_back(g[i]*(R(2)?1:-1));app(y,inv(z));app(w,y);report("braid",m,rainbow(m),w,rainbow(m));}
    else if(f=="smooth"){ // d=5 plat link on m bridges, then one crossing smoothed in one of two ways or changed
      int n=2*m,k=m-5;Mt u(n),Q(n);for(int i=0;i<n;i++)u[i]=Q[i]=i^1;if(k>1){Q[0]=2*k-1;Q[2*k-1]=0;for(int i=1;i<2*k-1;i+=2){Q[i]=i+1;Q[i+1]=i;}}
      W w=nu(n,1+R(4));if(w.empty())continue;int p=R(w.size());W a0=w,a1=w,a2=w;a0.erase(a0.begin()+p);a1[p]=100+abs(w[p]);a2[p]=-w[p];report("smooth0",m,Q,a0,u);report("smoothinf",m,Q,a1,u);report("change",m,Q,a2,u);}
  } }
