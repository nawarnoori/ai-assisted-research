// Input: tag, events (format of T1_w) of a 2-component link L whose double branched cover S has first Betti number 1.
// 1. finds the primitive integer Fox colouring a (arc i -> reflection T^{a_i}s of the infinite dihedral group), a(arc 0)=0;
// 2. forms the n x n matrix over Z[T,1/T] with one row per crossing: e_c -(1+T^{o-a})e_o + T^{o-a}e_a  (c,a the two lower arcs, o the upper arc);
//    its cokernel is the relative first homology of the infinite cyclic cover, with the two solutions (1) and (T^{a_i}) coming from the group;
// 3. prints determinants of n-2 rows (each row plus 0/1 times the two left-out rows) and n-2 columns as integer polynomials (values modulo P=2^61-1, interpolation).
// Output: tag n deg ; then lines "M c0 c1 ..." ; "." at the end
#include <bits/stdc++.h>
#include <cassert>
using namespace std; typedef long long ll; typedef __int128 L; const ll P=(1LL<<61)-1;
ll md(L a){ll r=a%P;return r<0?r+P:r;} ll pw(ll b,ll e){ll r=1;while(e){if(e&1)r=md((L)r*b);b=md((L)b*b);e>>=1;}return r;} ll inv(ll a){return pw(a,P-2);}
ll det(vector<vector<ll>>&m){int n=m.size();ll d=1;for(int c=0;c<n;c++){int p=c;while(p<n&&!m[p][c])p++;if(p==n)return 0;if(p!=c){swap(m[p],m[c]);d=md(-(L)d);}d=md((L)d*m[c][c]);ll iv=inv(m[c][c]);
  for(int r=c+1;r<n;r++)if(m[r][c]){ll f=md((L)m[r][c]*iv);for(int z=c;z<n;z++)if(m[c][z])m[r][z]=md(m[r][z]-(L)f*m[c][z]);}}return d;}
int main(int argc,char**argv){int nm=argc>1?atoi(argv[1]):4,maxdeg=argc>2?atoi(argv[2]):400;string line;mt19937_64 rng(5);
 while(getline(cin,line)){istringstream is(line);string tag,e;int i;if(!(is>>tag))continue;vector<int>par;auto f=[&](int x){while(par[x]!=x)x=par[x];return x;};auto nw=[&]{par.push_back(par.size());return (int)par.size()-1;};
  vector<int>st;vector<array<int,3>>X;while(is>>e>>i){if(e=="u"){int a=nw();st.insert(st.begin()+i,2,a);}else if(e=="n"){par[f(st[i])]=f(st[i+1]);st.erase(st.begin()+i,st.begin()+i+2);}
    else{int a=st[i],b=st[i+1];int o=e=="+"?a:b,u=e=="+"?b:a,c=nw();X.push_back({c,o,u});if(e=="+"){st[i]=c;st[i+1]=a;}else{st[i]=b;st[i+1]=c;}}}
  map<int,int>id;for(auto&x:X)for(int&y:x){y=f(y);} for(size_t k=0;k<par.size();k++)id.emplace(f(k),id.size()); for(auto&x:X)for(int&y:x)y=id[y]; int n=id.size();
  if((int)X.size()<n-2||(int)X.size()>n){cout<<tag<<" skip arcs "<<n<<" crossings "<<X.size()<<"\n.\n";continue;}
  // colouring: solve c=2o-a, a(arc 0)=0
  vector<vector<ll>>m(n+1,vector<ll>(n));for(int r=0;r<(int)X.size();r++){auto&x=X[r];m[r][x[0]]=md(m[r][x[0]]+1);m[r][x[1]]=md((L)m[r][x[1]]-2);m[r][x[2]]=md(m[r][x[2]]+1);}m[n][0]=1;
  vector<int>pc;int rk=0;vector<int>isp(n,0);for(int c=0;c<n;c++){int p=rk;while(p<=n&&!m[p][c])p++;if(p>n)continue;swap(m[p],m[rk]);ll iv=inv(m[rk][c]);for(auto&z:m[rk])z=md((L)z*iv);for(int r=0;r<=n;r++)if(r!=rk&&m[r][c]){ll g=m[r][c];for(int z=0;z<n;z++)m[r][z]=md(m[r][z]-(L)g*m[rk][z]);}pc.push_back(c);isp[c]=1;rk++;}
  if(rk!=n-1){cout<<tag<<" skip betti "<<n-rk<<"\n.\n";continue;} int fr=0;while(isp[fr])fr++; vector<ll>v(n,0);v[fr]=1;for(int r=0;r<rk;r++)v[pc[r]]=md(-(L)m[r][fr]);
  // rational reconstruction, common denominator
  ll den=1;bool ok=true;auto small=[&](ll a){return a>P/2?a-P:a;};for(int k=0;k<n;k++){ll a=md((L)v[k]*den);ll r0=P,r1=a,s0=0,s1=1;while(r1>1000000000LL){ll q=r0/r1;ll t=r0-q*r1;r0=r1;r1=t;t=s0-q*s1;s0=s1;s1=t;}if(llabs(s1)>1000000)ok=false;else den*=llabs(s1);if(den>1000000000LL)ok=false;}
  vector<ll>a(n);ll g=0;for(int k=0;k<n&&ok;k++){a[k]=small(md((L)v[k]*den));if(llabs(a[k])>1000000)ok=false;g=__gcd(g,llabs(a[k]));} if(!ok||!g){cout<<tag<<" skip colouring\n.\n";continue;} for(auto&z:a)z/=g;
  for(auto&x:X)assert(a[x[0]]==2*a[x[1]]-a[x[2]]);
  ll deg=0;for(auto&x:X)deg+=llabs(a[x[1]]-a[x[2]]); if(deg>maxdeg){cout<<tag<<" skip degree "<<deg<<"\n.\n";continue;}
  cout<<tag<<" n "<<n<<" deg "<<deg<<"\n"; int N=deg+1; vector<ll>t(N);for(int k=0;k<N;k++)t[k]=k+2;
  for(int q=0;q<nm;q++){int c1,c2,r1,r2;int tr=0;do{c1=rng()%n;c2=rng()%n;}while(a[c1]==a[c2]||(tr++<3000&&llabs(a[c1]-a[c2])!=1));do{r1=rng()%n;r2=rng()%n;}while(r1==r2);vector<int>e1(n),e2(n);for(int r=0;r<n;r++){e1[r]=rng()&1;e2[r]=rng()&1;}
   vector<ll>y(N);for(int k=0;k<N;k++){ll T=t[k];vector<vector<ll>>R(n,vector<ll>(n,0)),M;for(int r=0;r<(int)X.size();r++){auto&x=X[r];auto&w=R[r];ll d=a[x[1]]-a[x[2]];ll s=d<0?pw(T,-d):1,td=d<0?1:pw(T,d);
       w[x[0]]=md((L)w[x[0]]+s);w[x[1]]=md((L)w[x[1]]-s-td);w[x[2]]=md((L)w[x[2]]+td);}
     for(int r=0;r<n;r++){if(r==r1||r==r2)continue;vector<ll>z;for(int c=0;c<n;c++)if(c!=c1&&c!=c2)z.push_back(md((L)R[r][c]+(e1[r]?R[r1][c]:0)+(e2[r]?R[r2][c]:0)));M.push_back(z);}y[k]=M.empty()?1:det(M);}
   // Newton interpolation, then expansion
   vector<ll>c=y;for(int j=1;j<N;j++)for(int k=N-1;k>=j;k--)c[k]=md((L)md((L)c[k]-c[k-1])*inv(t[k]-t[k-j]));
   vector<ll>p{0};p.assign(N,0);for(int k=N-1;k>=0;k--){for(int j=N-1;j>0;j--)p[j]=md((L)p[j-1]-(L)p[j]*t[k]);p[0]=md((L)c[k]-(L)p[0]*t[k]);}
   cout<<"M";for(auto z:p)cout<<" "<<small(z);cout<<"\n";}
  cout<<"."<<endl;}}
