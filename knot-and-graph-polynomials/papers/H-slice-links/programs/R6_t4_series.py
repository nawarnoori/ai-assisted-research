# Step 1 of A3 for T(2,2l), every integer l, from the closed form N = t^l + (t^(l+2)+t^(3l+1))/(1+t).
# The coefficients of u^j, j<=3, are polynomials in l of degree <=3, so equality at more than 4 values of l proves equality.
from fractions import Fraction as F
def bi(a,j):
    r=F(1)
    for i in range(j): r=r*(a-i)/(i+1)
    return r
pw=lambda a:[bi(F(a),j) for j in range(4)]
mul=lambda a,b:[sum(a[i]*b[j-i] for i in range(j+1)) for j in range(4)]
inv=[F(1,2),F(-1,4),F(1,8),F(-1,16)]
for l in range(-10,11):
    N=[a+b for a,b in zip(pw(l),mul([x+y for x,y in zip(pw(l+2),pw(3*l+1))],inv))]
    assert N==[2,1+3*l,3*l*l,F(5*l**3-3*l*l,2)]
    D=[a-b for a,b in zip(mul(N,inv),pw(F(3*l,2)))]
    lam=F(l**3-l,6)
    assert D==[0,0,F(3*l*l,8),F(3,2)*lam+F(l,8)-F(3*l*l,8)+F(7*l**3,16)]
# Step 4: q1-(lam-k)/4 = (k+14k^3-9k^2)/3 is an even integer, and the two forms of the result agree because 4 | lam-k
assert all((k+14*k**3-9*k*k)%6==0 for k in range(6))
assert all((-4*lam+4*k-(4*lam-4*k))%32==0 for k in range(32) for lam in range(k%4,64,4))
print("all assertions hold")
