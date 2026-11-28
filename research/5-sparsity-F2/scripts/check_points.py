import pickle
from math import gcd
from functools import reduce
from itertools import combinations
from cube_odd_lib import C3
def chain_ok(E):
    seen=set(); cur=tuple(E)
    while cur not in seen:
        if len(cur) not in (3,5) or reduce(gcd,cur)!=1: return False
        seen.add(cur); cur=C3(cur)
    return True
surv=set()
for fn in ("fam_n2_L4.pkl","fam_n4_L7.pkl"):
    pts,unres=pickle.load(open(fn,"rb")); assert not unres
    for v in pts:
        E=(0,)+tuple(v)
        if chain_ok(E): surv.add(E)
print("chain-surviving points:", len(surv), "degrees:", sorted({E[-1] for E in surv}))
# independent brute force over all supports with d<=D
import sys
D=int(sys.argv[1]); bf=set()
for d in range(2,D+1):
    for w in (1,3):
        for mid in combinations(range(1,d),w):
            E=(0,)+mid+(d,)
            if chain_ok(E): bf.add(E)
print("brute force d<=%d survivors:"%D, len(bf), "degrees:", sorted({E[-1] for E in bf}))
print("family points cover brute force:", bf <= surv | {E for E in bf if False}, "| missing:", sorted(bf-surv)[:10])
for d in sorted({E[-1] for E in bf}): print(d, sorted(E for E in bf if E[-1]==d))
