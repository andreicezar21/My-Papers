# Hermite-type obstruction for Q6.3 at e=4: for j = 2^a+2^b+2^c, class sum must vanish if bijective
import numpy as np
from e4 import setup, Phi
def run(s):
    q,K,Fq,tr,e2=setup(s)
    Ag,Bg=np.meshgrid(Fq,Fq,indexing='ij'); al=Ag.ravel(); x=Bg.ravel()
    sel=(tr(al)==1)&(tr(x)==e2(al)); al=al[sel]; x=x[sel]
    m=K.mul; sq=lambda z:m(z,z)
    N=sq(x)^m(al,x)^m(al,sq(al)); D=N^x
    P=K.div(N^sq(al),D); a2=al^P^sq(P)
    d=K.div(x,D); wp=d^sq(d)
    res={}
    for (A,B,C) in [(0,1,2),(0,1,3),(0,2,3),(1,2,3),(0,1,4)]:
        if C>=s: continue
        pw=lambda z,i: K.frob(z,i)
        def Lsum(i0,i1):  # sum_{i=i0}^{i1-1} a2^{2^i}
            r=np.zeros_like(a2)
            for i in range(i0,i1): r^=pw(a2,i)
            return r
        G=m(pw(d,C),Lsum(A,B))^m(pw(d,B),Lsum(A,C))^m(pw(d,A),Lsum(B,C))
        tot=0
        for v in G.tolist(): tot^=v
        res[(A,B,C)]=tot
    return q,res
for s in [2,4,5,6,8,9,10,12]:
    print(run(s))
