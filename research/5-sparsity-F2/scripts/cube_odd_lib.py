from collections import Counter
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
