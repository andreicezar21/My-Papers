import numpy as np
from reduced import reduced, getK
for s in [2,4,5,6,8]:
    K=getK(2*s); a,lam,c,phi1=reduced(s,2,1)
    Nm=lambda z: K.mul(z,K.frob(z,s))
    print(s, (K.mul(lam,lam)==K.div(Nm(a),Nm(phi1))).all())
