import sys,re
from math import factorial
M=3**19*5**6*7**5*11;bad=N=0
for l in sys.stdin:
    a,b=map(int,re.match(r'T\((\d+),(\d+)\)',l).groups());k=a//2;m=b//a;c=[int(x) for x in l.split('|')[1].split()];F=m**k*factorial(2*k)//factorial(k)
    ok=not any(c[:k-1]) and c[k-1] in (F%M,-F%M);N+=1;bad+=not ok;print(a,b,'c_%d ='%(k-1),F,'ok' if ok else 'FAIL')
print(N,'links, failures',bad)
