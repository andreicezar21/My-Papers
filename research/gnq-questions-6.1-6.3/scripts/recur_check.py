import json
from cert import Fld
C=[c for c in json.load(open('certificates.json')) if c['s'] in (4,5)]
for c in C:
    s=c['s']; q=1<<s; F=Fld(4*s,c['field_poly'])
    n=1+(q-1)*q**2+(q-1)*q**4
    def g(x):
        from collections import deque
        win=deque([0]*(q-1)+[1])  # g_0..g_{q-1}
        # g_j = x*g_{j-q} + g_{j-q+1}
        for j in range(q,n+1):
            new=F.mul(x,win[0])^win[1]
            win.popleft(); win.append(new)
        return win[-1]
    a,b=g(c['x']),g(c['x_prime'])
    print(s,'recurrence values equal:',a==b,'matches S-formula value:',a==c['g'])
