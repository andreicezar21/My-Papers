# verify psi(v) = lam*v + W (Q6.3) and lam*v + W + lam + 1 (Q6.1) on U_1, general even k
import numpy as np
from gf import GF
for (s,k) in [(2,2),(2,4),(3,2),(3,4),(4,2),(2,6)]:
    q=1<<s; e=2*k; F=GF(s*e); X=F.elements()
    sig=lambda z,i=1: F.frob(z,s*i)
    def S(z,j):
        r=np.zeros_like(z); y=z.copy()
        for _ in range(j): r^=y; y=sig(y)
        return r
    v=X[sig(X,k)==(X^1)]
    psi1=v^S(v,k)^S(F.pow(v,q-1),k)
    psi3=v^S(v,k)^S(F.pow(v^1,q-1),k)
    a=F.mul(v,v)^v
    r=sig(v)^v
    rho=F.div(r,a)
    lam=1^S(rho,k)            # 1 + Tr_{K/q}(rho)  (S_k on K is the trace)
    W=np.zeros_like(v); Si=np.zeros_like(v); sr=r.copy(); sm=1^rho
    for i in range(k):
        W^=F.mul(sm,Si); Si^=sr; sr=sig(sr); sm=sig(sm)
    ok3=(psi3==(F.mul(lam,v)^W)).all()
    ok1=(psi1==(F.mul(lam,v)^W^lam^1)).all()
    # r = L(a)
    L=np.zeros_like(a); y=a.copy()
    for j in range(s): L^=y; y=F.mul(y,y)
    print((s,k),'psi3 ok',ok3,'psi1 ok',ok1,'r=L(a)',(L==r).all(),'lam=1+Tr(v^(q-1))',(lam==(1^S(F.pow(v,q-1),e))).all())
