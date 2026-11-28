import sys, time
from reduced import is_pp_reduced
cases=[(s,2) for s in range(2,13)]+[(s,4) for s in range(2,7)]+[(s,6) for s in range(2,5)]+[(2,8),(3,8),(2,10),(2,12)]
for s,k in cases:
    t=time.time()
    r1=is_pp_reduced(s,k,1); r3=is_pp_reduced(s,k,3)
    print(f"q=2^{s} e={2*k}: Q6.1 {r1}  Q6.3 {r3}  ({time.time()-t:.1f}s)",flush=True)
