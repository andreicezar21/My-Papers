from math import gcd
from itertools import combinations
from collections import Counter
from functools import reduce
def C3(E):
    cls=[[e for e in E if e%3==i] for i in range(3)]
    c=Counter()
    for S in cls:
        for x in S:
            for y in S: c[2*x+y]+=1
    for x in cls[0]:
        for y in cls[1]:
            for z in cls[2]: c[x+y+z]+=1
    return tuple(sorted(e//3 for e,v in c.items() if v%2))
import sys
D=int(sys.argv[1])
for d in range(3,D+1,2):
    one=0; chain=[]
    for w in (1,3):
        for mid in combinations(range(1,d),w):
            E=(0,)+mid+(d,)
            if reduce(gcd,E)!=1: continue
            G=C3(E)
            if len(G)<=5 and len(G)%2==1:
                one+=1
                # iterate
                seen={E}; cur=G; ok=True
                while cur not in seen:
                    seen.add(cur)
                    if len(cur)>5 or len(cur)%2==0 or reduce(gcd,cur)!=1: ok=False;break
                    cur=C3(cur)
                if ok: chain.append(E)
    print(d, one, len(chain), chain[:12] if len(chain)<=12 else chain[:6])
