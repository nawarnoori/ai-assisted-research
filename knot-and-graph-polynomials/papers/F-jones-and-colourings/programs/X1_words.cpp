// stdin: lines "n len g1 g2 ..."; g1 acts first. stdout: c_0..c_{j+3} modulo 3^10, j=(n-1)/2.
#include "X1_trace.h"
int main(){int n,l; while(scanf("%d %d",&n,&l)==2){Word w(l);for(int&g:w)if(scanf("%d",&g)!=1)return 1; D=n/2+5; Ser s=traceSeries(n,w); for(I a:s)printf("%d ",a); puts("");fflush(stdout);}}
