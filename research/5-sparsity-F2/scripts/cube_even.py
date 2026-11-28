# Cubing transform over F_2 for self-reciprocal pentanomials f=1+X^a+X^m+X^{2m-a}+X^{2m}
from math import gcd
from collections import Counter
def cube_transform(E):
    # E: set of exponents of f over F2. returns exponent set of G where G(X^3)=f0^3+f1^3+f2^3+f0f1f2
    cls=[[e for e in E if e%3==i] for i in range(3)]
    c=Counter()
    for S in cls:
        for x in S:
            for y in S: c[2*x+y]+=1
    for x in cls[0]:
        for y in cls[1]:
            for z in cls[2]: c[x+y+z]+=1
    out=sorted(e for e,v in c.items() if v%2)
    assert all(e%3==0 for e in out)
    return [e//3 for e in out]
surv=[]
for m in range(2,400):
    for a in range(1,m):
        if gcd(a,m)!=1: continue
        E={0,a,m,2*m-a,2*m}
        G=cube_transform(E)
        if len(G)<=5: surv.append((m,a,G))
print(len(surv))
for s in surv[:80]: print(s)
