# verify q=4 identities: phi3 = tau^2(a+e)+W ; wp(phi3)=tau a^2 ; phi3(w a)=phi3(a)+1 on A_w
import numpy as np
from reduced import reduced, getK
for k in [2,4,6,8,10]:
    s=2; K=getK(2*k); 
    a,lam,c,phi=reduced(2,k,3)
    w=[z for z in K.subfield(2) if z>1][0]  # an element of F4\F2
    b=[a]; 
    for n in range(1,2*k): b.append(K.frob(b[-1],1))
    tau=np.zeros_like(a)
    for n in range(0,2*k,2): tau^=b[n]
    e=np.zeros_like(a); P=np.zeros_like(a); W=np.zeros_like(a)
    for n in range(2*k):
        e^=K.mul(b[n],P)
        if n%2==0: W^=K.mul(b[n],P)
        P^=b[n]
    t2=K.mul(tau,tau)
    ok1=(phi==(K.mul(t2,a^e)^W)).all()
    ok2=((K.mul(phi,phi)^phi)==K.mul(tau,K.mul(a,a))).all()
    d=dict(zip(a.tolist(),phi.tolist()))
    Aw=a[tau==w]
    ok3=all(d[int(K.mul(w,x))]==d[int(x)]^1 for x in Aw)
    print(k, ok1, ok2, ok3, set(np.unique(e).tolist()))
