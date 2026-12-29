// usage: X2_words D p K < file with "n len letters..."; prints d_p, c_j mod p^K, valuations, level (p=3)
#include "X2_tl.h"
int main(int c,char**v){int D=atoi(v[1]),p=atoi(v[2]),K=atoi(v[3]);U M=1;for(int i=0;i<K;i++)M*=p;int n,l;map<int,TL*>T;
 while(scanf("%d %d",&n,&l)==2){Word w(l);for(int&g:w)if(scanf("%d",&g)!=1)return 1;if(!T[n])T[n]=new TL(n,D,M);
  auto r=T[n]->jones(w);printf("n=%d crossings=%d d_%d=%d colours_fixed_mod_3^19=%d\n  c mod %d^%d:",n,l,p,dp(n,w,p),(int)trivialColour(n,w,1162261467LL),p,K);
  for(U a:r)printf(" %llu",(unsigned long long)a);printf("\n  v:");int lev=1000;for(int j=0;j<D;j++){int e=val(r[j],p);printf(" %d",e);lev=min(lev,2*e+j);}printf("\n  min(2v+j)=%d\n",lev);fflush(stdout);}}
