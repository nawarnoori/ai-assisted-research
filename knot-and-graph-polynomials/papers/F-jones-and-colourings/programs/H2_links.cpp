// Tests Theorem P and every intermediate statement on links given by a family.  usage: H2_links family n seed count
#include "H2_core.h"
Tally T; map<string,int> types; map<int,int> rhos; double maxlog=0; int nbig=0;
int dd(const W&w,int n){auto s=smith(w,n);int d=0;for(int e:s.e)d+=e>0;return d;}
double logdet(const W&w,int n){int r=n-1;vector<vector<long double>>A(r,vector<long double>(r));for(int k=0;k<r;k++){vector<long double>y(n,0);y[k]=y[k+1]=1;for(size_t z=w.size();z--;){int i=abs(w[z])-1;long double a=y[i],b=y[i+1];if(w[z]>0)y[i]=2*a-b,y[i+1]=a;else y[i]=b,y[i+1]=2*b-a;}long double a=0;for(int j=0;j<r;j++){a=y[j]-a;A[j][k]=a-(j==k);}}
  long double L=0;for(int s=0;s<r;s++){int p=s;for(int i=s;i<r;i++)if(fabsl(A[i][s])>fabsl(A[p][s]))p=i;swap(A[p],A[s]);if(fabsl(A[s][s])<1e-6)return -1;L+=log10l(fabsl(A[s][s]));for(int i=s+1;i<r;i++){long double f=A[i][s]/A[s][s];for(int j=s;j<r;j++)A[i][j]-=f*A[s][j];}}return L;}
void test(const W&w,int n){auto S=smith(w,n);vector<Vc>K;vector<int>ex;for(int j=0;j<n-1;j++)if(S.e[j]>0)K.push_back(S.V[j]),ex.push_back(S.e[j]);int d=K.size();
  auto red=[&](vector<Vc>k,ll m){for(auto&v:k)for(auto&a:v)a%=m;return k;};auto K3=red(K,3);
  if(d==2){P c=evalV(w,n);T.ck("d=2: 3 | c_1",c[1]%3==0,w,n);T.ck("d=2: c_1 = D Q(12;12) mod 3 (Lemma 5a)",(c[1]-Dof(w,n,K3,3)*Q(w,K3[0],K3[1],K3[0],K3[1],3))%3==0,w,n);
    if(ex[0]>1){auto K9=red(K,9);T.ck("d=2: c_1 = D Q(12;12) mod 9 (Lemma 5a)",(c[1]-Dof(w,n,K9,9)*Q(w,K9[0],K9[1],K9[0],K9[1],9))%9==0,w,n);}return;}
  if(d!=4)return; string ty;for(int e:ex)ty+=(ty.empty()?"":",")+(e==8?string("0 or >=3^8"):"3^"+to_string(e));types[ty]++;double L=logdet(w,n);maxlog=max(maxlog,L);nbig+=L>6;
  P c=evalV(w,n);T.ck("81|c0, 27|c1, 3|c2, 3|c3 (Paper E)",c[0]%81==0&&c[1]%27==0&&c[2]%3==0&&c[3]%3==0,w,n);int be=c[2]/3%3,al=md(c[4]-be,3);T.ck("alpha not 0",al!=0,w,n);int rho=al*be%3;rhos[rho]++;
  W wl=w;static bool neg=getenv("NEGATIVE_CONTROL");if(neg){int p=Rn(wl.size());wl[p]=-wl[p];}
  int lam=Q(neg?wl:w,K3[0],K3[1],K3[2],K3[3],3);T.ck("THEOREM P: rho = -lambda^2",(rho+lam*lam)%3==0,w,n);T.ck("rho is not 1",rho!=1,w,n);
  static const int I[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}},sg[6]={1,-1,1,1,-1,1};auto tens=[&](const vector<Vc>&k,ll m){Mx q(6,Vc(6));for(int a=0;a<6;a++)for(int b=0;b<6;b++)q[a][b]=Q(w,k[I[a][0]],k[I[a][1]],k[I[b][0]],k[I[b][1]],m);return q;};
  auto q=tens(K3,3);bool ok=true;for(int a=0;a<6;a++)for(int b=0;b<6;b++)ok&=md(q[a][b]-(a+b==5?sg[a]*lam:0),3)==0;T.ck("Lemma 6: Q = lambda det mod 3",ok,w,n);
  int D=Dof(w,n,K3,3);T.ck("Lemma 8: alpha = D mod 3",(al-D)%3==0,w,n);
  // Lemma 4 on the whole kernel of B-1 on W/27, also with 3-torsion that is not free
  for(ll m:{9,27}){int lv=m==9?2:3;vector<Vc>g;for(int j=0;j<n-1;j++){int e=min(S.e[j],lv);if(!e)continue;ll f=1;for(int z=e;z<lv;z++)f*=3;Vc v=S.V[j];for(auto&a:v)a=a*f%m;g.push_back(v);}
    auto rd=[&]{Vc v(n,0);for(auto&k:g){int u=Rn(m);for(int j=0;j<n;j++)v[j]=(v[j]+u*k[j])%m;}return v;};Vc a=rd(),b=rd(),x=rd(),y=rd();Vc f0(n,1),al(n);for(int j=0;j<n;j++)al[j]=j%2?m-1:1;string s=" on ker mod "+to_string(m);
    T.ck("kernel vectors are fixed"+s,run(w,a,m)==a&&run(w,y,m)==y,w,n);T.ck("Lemma 4(a)"+s,Q(w,a,b,x,y,m)==Q(w,x,y,a,b,m),w,n);T.ck("Lemma 4(b)"+s,(Q(w,a,b,x,y,m)+Q(w,b,x,a,y,m)+Q(w,x,a,b,y,m))%m==0,w,n);
    auto ca=cov(a,m),cb=cov(b,m);T.ck("Lemma 4(c)"+s,!Qg(w,ca,cb,x,f0,m)&&!Qg(w,al,ca,x,y,m)&&!Qg(w,al,ca,f0,y,m)&&!Qg(w,al,ca,x,f0,m),w,n);T.ck("two routines for Q agree"+s,Qg(w,ca,cb,x,y,m)==Q(w,a,b,x,y,m),w,n);}
  if(ex[0]>1){auto K9=red(K,9);auto q=tens(K9,9);ll T2=0;for(int a=0;a<6;a++)for(int b=0;b<6;b++)T2+=sg[a]*sg[b]*q[a][b]*q[5-a][5-b];T2=md(T2*5,9);ll D9=Dof(w,n,K9,9);
    T.ck("free case: Bianchi sum 0 mod 9",md(q[0][5]-q[1][4]+q[2][3],9)==0,w,n);T.ck("Lemma 5b: c_2 = D T mod 9",md(c[2]-D9*T2,9)==0,w,n);T.ck("Lemma 7: c_2 = -3 D lambda^2 mod 9",md(c[2]+3*D9*lam*lam,9)==0,w,n);T.ck("free case: D mod 9 reduces to D mod 3",(D9-D)%3==0,w,n);}}
W cube(int n,int e){return W(e,(Rn(2)?1:-1)*(1+Rn(n-1)));}
// random word brought to d = target by changing, inserting and deleting single letters
bool anneal(W&w,int n,int len,int target){w=rw(n,len);int d=dd(w,n);for(int it=0;it<6000&&d!=target;it++){W v=w;int z=Rn(3),p=Rn(v.size()+1);if(z==0||v.size()<8)v.insert(v.begin()+p,rw(n,1)[0]);else if(p==(int)v.size())continue;else if(z==1)v.erase(v.begin()+p);else v[p]=rw(n,1)[0];int e=dd(v,n);if(abs(e-target)<=abs(d-target)||Rn(400)==0)w=v,d=e;}return d==target;}
W sumparts(int n,int k){W w;while(k--){int z=Rn(8);W b=z<3?cc(Rn(n-4)):cube(n,z==3?3:z==4?9:z==5?27:z==6?15:21);if(Rn(2))b=inv(b);app(w,conj(rw(n,Rn(2*n)),b));}return w;}
int main(int c,char**a){string f=a[1];int n=atoi(a[2]);rng.seed(atoi(a[3])*1000+n);int cnt=atoi(a[4]),tries=0;
  for(int done=0;done<cnt&&tries<100*cnt;tries++){W w;
    if(f=="walk"){if(!anneal(w,n,2*n+Rn(4*n),4))continue;}
    else if(f=="walk2"){if(!anneal(w,n,2*n+Rn(4*n),2))continue;test(w,n);done++;continue;}
    else if(f=="mixed"){w=sumparts(n,1+Rn(4));for(int i=0;i<n-5;i++)app(w,conj(rw(n,Rn(2*n)),rw(n,1)));}
    else if(f=="walkmixed"){if(!anneal(w,n,2*n+Rn(2*n),4))continue;app(w,sumparts(n,1+Rn(2)));}
    else if(f=="big"){ // several conjugates of c^+-1 and many twists by multiples of 3: mostly finite H with torsion prime to 3
      for(int i=Rn(4);i--;){W b=cc(Rn(n-4));app(w,conj(rw(n,3*n),Rn(2)?b:inv(b)));}for(int i=0;i<n-5;i++)app(w,conj(rw(n,3*n),rw(n,1)));for(int i=0;i<n+2;i++){static const int e[6]={3,3,6,15,21,33};app(w,conj(rw(n,Rn(3*n)),cube(n,e[Rn(6)])));}}
    else if(f=="sum"||f=="split"){ // two closed braids side by side, sharing one strand (connected sum) or not (split union), then conjugated
      int n1=2+Rn(n-3),n2=f=="sum"?n+1-n1:n-n1;int tot=f=="sum"?4:3;W x,y;int d1=Rn(min(tot,n1-1)+1),d2=tot-d1;if(d2>n2-1||n2<2)continue;if(!anneal(x,n1,3*n1+Rn(10),d1)||!anneal(y,n2,3*n2+Rn(10),d2))continue;if(n1>=5&&Rn(2))app(x,conj(rw(n1,8),cc(Rn(n1-4))));if(n2>=5&&Rn(2))app(y,conj(rw(n2,8),cc(Rn(n2-4))));int sh=f=="sum"?n1-1:n1;w=x;for(int l:y)w.push_back(l>0?l+sh:l-sh);w=conj(rw(n,Rn(n)),w);}
    if(dd(w,n)!=4)continue;test(w,n);done++;}
  printf("family %s strands %d: rho=0 %d, rho=-1 %d, rho=1 %d; links with |H|>10^6: %d, largest |H| 10^%.1f\n",f.c_str(),n,rhos[0],rhos[2],rhos[1],nbig,maxlog);T.print();vector<pair<int,string>>v;for(auto&t:types)v.push_back({t.second,t.first});sort(v.rbegin(),v.rend());printf("  3-parts of H (%zu types):",v.size());for(size_t i=0;i<v.size()&&i<14;i++)printf(" (%s):%d",v[i].second.c_str(),v[i].first);puts("");}
