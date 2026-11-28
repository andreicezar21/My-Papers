# e=4 (k=2) coordinates: a = x + alpha r,  B = {(alpha,x): Tr alpha=1, Tr x = e2(alpha)}
import numpy as np
from gf import GF
from reduced import reduced, getK

def setup(s):
    q=1<<s; K=getK(2*s); Fq=K.subfield(s)
    def tr(z):  # Tr_{q/2} on elements of Fq inside K
        t=np.zeros_like(z); y=z.copy()
        for j in range(s): t^=y; y=K.frob(y,1)
        return t
    def e2(z):
        t=np.zeros_like(z); P=np.zeros_like(z); y=z.copy()
        for j in range(s): t^=K.mul(y,P); P^=y; y=K.frob(y,1)
        return t
    return q,K,Fq,tr,e2

def Phi(s,which,al,x,K):
    m=K.mul; sq=lambda z: m(z,z)
    N=sq(x)^m(al,x)^m(al,sq(al)); D=N^x
    P=K.div(N^sq(al),D)
    Q=K.div(m(x,al^1),D) if which==1 else K.div(m(al,x),D)
    al2=al^P^sq(P)
    x2=x^Q^sq(Q)^m(al,P)^m(al^1,sq(P))^m(sq(P),P)
    return al2,x2,D

if __name__=='__main__':
    for s in [2,3,4,5,6,8]:
        q,K,Fq,tr,e2=setup(s)
        A,B=np.meshgrid(Fq,Fq,indexing='ij'); al=A.ravel(); x=B.ravel()
        sel=(tr(al)==1)&(tr(x)==e2(al)); al=al[sel]; x=x[sel]
        # compare with reduced phi: a = x + al r, r=L(a)
        for which in [1,3]:
            al2,x2,D=Phi(s,which,al,x,K)
            if (D==0).any():
                print(s,which,'D zero count',(D==0).sum()); continue
            ok=((tr(al2)==1)&(tr(x2)==e2(al2))).all()
            pairs=set(zip(al2.tolist(),x2.tolist()))
            print(s,which,'|B|',len(al),'in B',ok,'bijective',len(pairs)==len(al))
