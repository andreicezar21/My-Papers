import flint
from sympy import factorint, divisors
X=flint.nmod_poly([0,1],2)
def supp(p): return tuple(i for i,c in enumerate(p.coeffs()) if int(c))
def maxw_layer(d):
    # max weight of irreducible factors of Phi_d over F2 (d odd)
    P=X**d-1
    for e in divisors(d):
        if e<d: P=P//cyc[e]
    cyc[d]=P
    return max(len(supp(f)) for f,_ in P.factor()[1]) if d>1 else 2
cyc={1:X-1}
for d in (35,93,155,217,219,365,511,2263):
    for e in divisors(d): 
        if e not in cyc: maxw_layer(e)
    print(d, "max weight in Phi_d:", max(len(supp(f)) for f,_ in cyc[d].factor()[1]))
ALLOWED={1,3,5,7,15,21,31,73}
import sys
N=int(sys.argv[1]); mism=0; cnt=0
layer={}
for m in range(1,N+1,2):
    for e in divisors(m):
        if e not in layer:
            if e not in cyc: maxw_layer(e)
            layer[e]=max(len(supp(f)) for f,_ in cyc[e].factor()[1]) if e>1 else 2
    sparse=all(layer[e]<=5 for e in divisors(m))
    rad=1
    for p in factorint(m): rad*=p
    if sparse!=(rad in ALLOWED): mism+=1; print("MISMATCH",m)
    cnt+=1
print("checked odd m <=",N,":",cnt,"mismatches:",mism)
