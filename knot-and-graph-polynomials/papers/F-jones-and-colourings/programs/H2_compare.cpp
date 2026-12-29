// writes braids (random, n=5,7,9) and own V mod 729; the script H2_compare.py compares with M18_eval up to units
#include "H2_core.h"
int main(int c,char**a){rng.seed(5);int cnt=atoi(a[1]);for(int i=0;i<cnt;i++){int n=5+2*Rn(3);W w=rw(n,10+Rn(60));if(Rn(2))app(w,conj(rw(n,n),cc(Rn(n-4))));P p=evalV(w,n);printf("%d",n);for(ll x:p)printf(" %lld",x%729);printf(" w");for(int l:w)printf(" %d",l);puts("");}}
