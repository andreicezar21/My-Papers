import numpy as np
from gf import GF
from math import gcd
def test(s,k,which):
    q=1<<s; e=2*k; F=GF(s*e); x=F.elements()
    sig=lambda z,i=1: F.frob(z,s*i)
    U1=x[sig(x,k)==(x^1)]
    v=[U1]
    for i in range(1,e): v.append(sig(v[-1]))
    # psi1(v) = v + S_k(v) + S_k(v^{q-1}) ; psibar = psi1/T(psi1)
    def Sk(z):
        r=np.zeros_like(z); y=z.copy()
        for i in range(k): r^=y; y=sig(y)
        return r
    if which==1:
        p=U1^Sk(U1)^Sk(F.pow(U1,q-1))
    else:
        p=U1^Sk(U1)^Sk(F.pow(U1^1,q-1))
    T=p^sig(p,k)
    if (T==0).any(): return None
    w=F.div(p,T)
    z=F.div(U1,U1^1); z2=F.div(w,w^1)
    M=q**k+1
    # discrete logs: z in mu_M ; g = prim^((2^m-1)/M)
    N=F.N
    lz=F.log[z]; lz2=F.log[z2]
    assert (lz%(N//M)==0).all()
    lz//= (N//M); lz2//=(N//M)
    # find m with lz2 = m*lz mod M
    # pick an element with lz coprime to M
    i=[j for j in range(len(lz)) if gcd(int(lz[j]),M)==1][0]
    m=(int(lz2[i])*pow(int(lz[i]),-1,M))%M
    ok=((lz*m - lz2)%M==0).all()
    return m, ok, M
for (s,k) in [(2,2),(3,2),(4,2),(5,2),(2,4)]:
    for which in [1,3]:
        print(s,k,which,test(s,k,which))
