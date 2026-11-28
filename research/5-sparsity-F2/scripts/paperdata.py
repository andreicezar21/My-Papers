import flint, random
from math import gcd
from cube_odd_lib import C3
from sympy import divisors, n_order
X=flint.nmod_poly([0,1],2)
def supp(p): return tuple(i for i,c in enumerate(p.coeffs()) if int(c))
# even case table: generic weight of C3 for f=1+X^a+X^m+X^{2m-a}+X^{2m}, m>=7 by residues
print("EVEN TABLE (a mod 3, m mod 3): set of weights over random samples with m>=7")
for ra in range(3):
  for rm in range(3):
    if ra==0 and rm==0: continue
    ws=set()
    for _ in range(400):
        m=random.randrange(7,5000)
        if m%3!=rm: continue
        a=random.randrange(1,m)
        if a%3!=ra or gcd(a,m)!=1: continue
        ws.add(len(C3({0,a,m,2*m-a,2*m})))
    print((ra,rm),sorted(ws))
print("small m<=6:")
for m in range(2,7):
    for a in range(1,m):
        if gcd(a,m)==1: print(" m=%d a=%d weight=%d"%(m,a,len(C3({0,a,m,2*m-a,2*m}))))
def cyc(d):
    P=X**d-1
    for e in divisors(d):
        if e<d: P=P//cyc(e)
    return P
from functools import lru_cache
cyc=lru_cache(None)(cyc)
print("CERTIFICATES")
for d in (17,23,89,127,35,93,155,217,219,365,511,2263):
    fs=[f for f,_ in cyc(d).factor()[1]]
    f=max(fs,key=lambda f:(len(supp(f)),-f.degree()))
    s=supp(f)
    print(d, n_order(2,d), len(fs), "maxweight",len(s), "support", s if len(s)<=13 else "(weight %d)"%len(s))
print("Phi_73 supports:", sorted(supp(f) for f,_ in cyc(73).factor()[1]))
