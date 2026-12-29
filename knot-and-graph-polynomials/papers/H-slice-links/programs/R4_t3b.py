from functools import reduce
def mulp(l,m):
    r=[0]*(len(l)+len(m)-1)
    for i,x in enumerate(l):
        for j,y in enumerate(m): r[i+j]+=x*y
    return r
M3=reduce(mulp,[[-1,1]]*3+[[1,1,1],[1,0,1]])
