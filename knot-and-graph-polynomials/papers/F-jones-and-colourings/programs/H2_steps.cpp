// Lemma 3 (all vectors, by search), Lemma 2 (carried out), Lemma 6 step 1 (every plane tried), Lemma 8 steps 1-3 (exact, in F_p with a primitive sixth root of 1), invariance under 3-moves.
// usage: H2_steps n seed count
#include "H2_core.h"
Tally T; const ll p=1000000087LL*1; ll PR=0,Z=0;
bool prime(ll q){for(ll i=2;i*i<=q;i++)if(q%i==0)return false;return true;}
W cube(int n,int e){return W(e,(Rn(2)?1:-1)*(1+Rn(n-1)));}
map<Vc,pair<W,int>> orb; // vector of W/3 -> (g,i) with v = b(g)w_i
void lemma3(int n){deque<Vc> q;for(int i=1;i<n;i++){Vc y(n,0);y[i-1]=y[i]=1;orb[y]={W{},i};q.push_back(y);}while(!q.empty()){Vc y=q.front();q.pop_front();auto r=orb[y];for(int l=1-n;l<n;l++)if(l){Vc z=y;act(z,l,3);if(!orb.count(z)){W g{l};app(g,r.first);orb[z]={g,r.second};q.push_back(z);}}}
  ll t=1;for(int i=1;i<n;i++)t*=3;printf("Lemma 3, n=%d: vectors reached %zu, non-zero vectors of W/3 %lld\n",n,orb.size(),t-1);}
vector<Vc> ker(const W&w,int n,int lev,ll m){auto S=smith(w,n);vector<Vc>K;for(int j=0;j<n-1;j++)if(S.e[j]>=lev){Vc v=S.V[j];for(auto&a:v)a%=m;K.push_back(v);}return K;}
Vc rnd3(int n){for(;;){Vc a(n+1,0);bool z=false;for(int i=1;i<n;i++)a[i]=Rn(3),z|=a[i]>0;if(z)return fromreg(a,3);}}
int main(int c,char**a){int n=atoi(a[1]);rng.seed(atoi(a[2]));int cnt=atoi(a[3]);lemma3(n);
  for(PR=1000000009;;PR++)if(PR%6==1&&prime(PR))break;for(ll g=2;;g++){Z=pw(g,(PR-1)/6,PR);if((Z*Z-Z+1)%PR==0)break;}
  auto rhoP=[&](const P&c){int be=c[2]/3%3,al=md(c[4]-be,3);return al*be%3;};
  for(int done=0;done<cnt;){W w;for(int k=Rn(4);k--;){W b=cc(Rn(n-4));app(w,conj(rw(n,2*n),Rn(2)?b:inv(b)));}for(int k=Rn(4);k--;)app(w,conj(rw(n,n),cube(n,3)));for(int i=0;i<n-5;i++)app(w,conj(rw(n,2*n),rw(n,1)));
    auto K=ker(w,n,1,3);if(K.size()!=4)continue;done++;int lam=Q(w,K[0],K[1],K[2],K[3],3),r0=rhoP(evalV(w,n));
    // Lemma 6 step 1: random plane P in K3, two crossings that cut K3 to P
    {int f1[4],f2[4];for(;;){for(int j=0;j<4;j++)f1[j]=Rn(3),f2[j]=Rn(3);bool ind=false;for(int i=0;i<4;i++)for(int j=0;j<4;j++)ind|=(f1[i]*f2[j]-f1[j]*f2[i])%3!=0;if(ind)break;}
     auto find=[&](int*f){for(;;){Vc v=rnd3(n);bool ok=true;for(int j=0;j<4;j++)ok&=form(v,K[j],3)==f[j]%3;if(ok)return v;}};Vc v1=find(f1),v2=find(f2);auto g1=orb[v1],g2=orb[v2];W w2=w;app(w2,conj(g1.first,W{(Rn(2)?1:-1)*g1.second}));app(w2,conj(g2.first,W{(Rn(2)?1:-1)*g2.second}));
     auto K2=ker(w2,n,1,3);T.ck("Lemma 6 step 1: d = 2",K2.size()==2,w2,n);if(K2.size()==2){bool in=true;for(auto&k:K2)in&=run(w,k,3)==k&&!form(v1,k,3)&&!form(v2,k,3);T.ck("Lemma 6 step 1: kernel is the plane",in,w2,n);
       ll q2=Q(w2,K2[0],K2[1],K2[0],K2[1],3),q1=Q(w,K2[0],K2[1],K2[0],K2[1],3);T.ck("Lemma 6 step 1: Q of L'' = Q of L on the plane, = 0",q1==0&&q2==0,w2,n);P c2=evalV(w2,n);T.ck("Lemma 6 step 1: 3 | c_1 for L''",c2[1]%3==0,w2,n);}}
    // Lemma 2: make phi = 0 by conjugates of cubes, greedy search over v
    {W x=w;auto phi=[&](const W&x){auto L=K;Mx f(4,Vc(4));bool sym=true,dv=true;for(int j=0;j<4;j++){Vc y=run(x,K[j],9);for(int q=0;q<n;q++)y[q]=md(y[q]-K[j][q],9);/* K_j lifted to W/9 below */
           for(int i=0;i<4;i++)f[i][j]=0;}
         vector<Vc> Lf;for(auto&k:K){auto r=reg(k,3);r[n]=0;Lf.push_back(fromreg(r,9));}for(int j=0;j<4;j++){Vc y=run(x,Lf[j],9);for(int q=0;q<n;q++)y[q]=md(y[q]-Lf[j][q],9);for(int i=0;i<4;i++)f[i][j]=form(Lf[i],y,9);}
         for(int i=0;i<4;i++)for(int j=0;j<4;j++)sym&=f[i][j]==f[j][i],dv&=f[i][j]%3==0;return make_tuple(f,sym,dv);};
      auto[f,sym,dv]=phi(x);T.ck("Lemma 2: phi divisible by 3 and symmetric",sym&&dv,w,n);
      auto wt=[&](const Mx&f){int s=0;Mx g=f;/* rank over F_3 */vector<Vc>g3(4,Vc(4));for(int i=0;i<4;i++)for(int j=0;j<4;j++)g3[i][j]=f[i][j]/3%3;int r=0;for(int c=0;c<4;c++){int q=-1;for(int i=r;i<4;i++)if(g3[i][c]){q=i;break;}if(q<0)continue;swap(g3[q],g3[r]);for(int i=0;i<4;i++)if(i!=r&&g3[i][c]){ll u=g3[i][c]*g3[r][c]%3;for(int j=0;j<4;j++)g3[i][j]=md(g3[i][j]-u*g3[r][j],3);}r++;}return r+s;};
      bool pred=true;int moves=0;while(wt(f)&&moves<4000){Vc v=rnd3(n);int e=Rn(2)?1:-1;auto o=orb[v];ll mu[4];for(int j=0;j<4;j++)mu[j]=form(v,K[j],3);Mx g=f;for(int i=0;i<4;i++)for(int j=0;j<4;j++)g[i][j]=md(f[i][j]+3*e*mu[i]*mu[j],9);
        if(wt(g)<wt(f)||(Rn(50)==0&&wt(g)==wt(f))){W y=x;app(y,conj(o.first,W(3,e*o.second)));auto[h,s2,d2]=phi(y);pred&=h==g&&s2&&d2;x=y;f=h;}moves++;}
      T.ck("Lemma 2: change of phi as predicted",pred,w,n);auto K9=ker(x,n,2,9);T.ck("Lemma 2: four factors divisible by 9 reached",K9.size()==4&&ker(x,n,1,3).size()==4,x,n);P cx=evalV(x,n);T.ck("Lemma 1: rho unchanged by the 3-moves",rhoP(cx)==r0,x,n);T.ck("lambda unchanged by the 3-moves",Q(x,K[0],K[1],K[2],K[3],3)==lam,x,n);
      if(K9.size()==4){Vc b0=K9[0],b1=K9[1],b2=K9[2],b3=K9[3];int l=Q(x,b0,b1,b2,b3,3);ll D=Dof(x,n,K9,9);T.ck("Lemma 7 after the 3-moves: c_2 = -3 D lambda^2 mod 9",md(cx[2]+3*D*l*l,9)==0,x,n);}}
    // Lemma 8
    {vector<Vc>v;Mx M;for(;;){v.clear();M.assign(4,Vc(4));for(int i=0;i<4;i++){v.push_back(rnd3(n));for(int j=0;j<4;j++)M[i][j]=form(v[i],K[j],3);}if(detm(M,3))break;}
      auto word=[&](array<int,4>ty){W y;for(int j=0;j<4;j++)if(ty[j]){auto o=orb[v[j]];app(y,conj(o.first,ty[j]==3?W{1000+o.second}:W(ty[j],o.second)));}app(y,w);return y;};
      ll zi=inv(Z,PR),want=(1+zi)%PR;array<int,4>ty;for(auto&t:ty)t=Rn(4);int r=0;for(int t:ty)r+=t>0;W y=word(ty);bool hasH=count(ty.begin(),ty.end(),3)>0;if(!hasH){int d=ker(y,n,1,3).size();T.ck("Lemma 8 step 1: d = 4 - r (crossings only)",d==4-r,y,n);}
      int j=Rn(4);auto A=ty,B=ty;A[j]=0;B[j]=3;ll q0=evalVp(word(A),n,Z,PR),q1=evalVp(word(B),n,Z,PR);T.ck("Lemma 8 step 2: V_0 = (1+1/zeta) V_inf, V_inf not 0",q1&&q0==(__int128)want*q1%PR,word(A),n);
      A[j]=1;ll o1=evalVp(word(A),n,Z,PR);T.ck("Lemma 8 step 2: V_1 = V_0 - V_inf",md(o1-q0+q1,PR)==0,w,n);A[j]=2;ll o2=evalVp(word(A),n,Z,PR);T.ck("Lemma 8 step 2: V_2 = V_0 - (1-zeta)V_inf",md(o2-q0+(__int128)md(1-Z,PR)*q1%PR,PR)==0,w,n);
      P c=evalV(word({3,3,3,3}),n);T.ck("Lemma 8 step 3: V(X1X2X3X4 S)(t=-1) = D mod 3",md(c[0]-Dof(w,n,K,3),3)==0,w,n);}
  }
  printf("strands %d, seed %s, links %d\n",n,a[2],cnt);T.print();}
