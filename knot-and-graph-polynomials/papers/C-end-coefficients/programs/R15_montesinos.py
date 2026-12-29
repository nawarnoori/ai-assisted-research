from R15_bracket import *
F=Fraction
bad=0;n0=0
# explicit families of the paper
for name,x,ks in (('K',F(2,3),(2,3,4)),('L',F(1,2),(2,3))):
    for n in range(2,9):
        for k in ks:
            D=close(*montesinos([F(-1,k)]+[x]*n)); c,m,s,a,b=info(D); n0+=1
            want=(3*n+k if name=='K' else 2*n+k)
            ok=c==want and c-s==2 and sorted((abs(a),abs(b)))==[1,n] and (name=='L' or m==1); bad+=not ok
            print(name,n,k,'c',c,'comp',m,'span',s,'ends',a,b,'OK' if ok else 'BAD')
# referee's refinement: larger end e <= floor((c+mu-3)/3); is it attained for every mu and every c in range?
att={}
import itertools
for a in range(0,6):
  for a2 in range(0,2):
    for h in range(0,7):
      for k in (2,3,4):
        n=a+a2+h
        if n<2: continue
        D=close(*montesinos([F(-1,k)]+[F(2,3)]*a+[F(3,5)]*a2+[F(1,2)]*h)); c,m,s,x,y=info(D)
        e=max(abs(x),abs(y)); assert c-s==2 and min(abs(x),abs(y))==1 and e==n,(a,a2,h,k,c,s,x,y)
        assert e<=(c+m-3)//3 and e<=(c-2)//2
        att.setdefault((m,c),set()).add(e==min((c+m-3)//3,(c-2)//2))
print('bad',bad,'of',n0)
for m in range(1,8): print('components',m,'crossings where the refined bound is attained:',sorted(c for (mm,c),v in att.items() if mm==m and True in v))
