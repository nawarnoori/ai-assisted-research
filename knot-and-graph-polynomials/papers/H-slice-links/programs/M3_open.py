def opened(w,n,i):
    k=n-2-i
    return [('u',j) for j in range(i)]+[('u',2*i+2+j) for j in range(k)]+[('+' if l>0 else '-',i+abs(l)-1) for l in w]+[('n',2*i+2+j) for j in reversed(range(k))]+[('n',j) for j in reversed(range(i))]
