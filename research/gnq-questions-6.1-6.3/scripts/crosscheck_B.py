# value-level check: B-model Phi(alpha,x) == coordinates of reduced phi(a)
import numpy as np
from reduced import reduced, getK
from e4 import Phi
for s in [2,4,5,6,8,9,10]:
    K=getK(2*s)
    for which in [1,3]:
        a,lam,c,phi=reduced(s,2,which)
        if (lam==0).any(): continue
        conj=lambda z: K.frob(z,s)
        def coords(z):
            al=z^conj(z)
            r=np.zeros_like(z); y=z.copy()
            for j in range(s): r^=y; y=K.frob(y,1)
            x=z^K.mul(al,r)
            return al,x
        al,x=coords(a); A2,X2=coords(phi)
        PA,PX,D=Phi(s,which,al,x,K)
        print(s,which,'alpha in Fq',np.isin(al,K.subfield(s)).all(),'x in Fq',np.isin(x,K.subfield(s)).all(),
              'Phi matches',((PA==A2)&(PX==X2)).all())
