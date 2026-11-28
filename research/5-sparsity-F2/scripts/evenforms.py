# symbolic forms (alpha, beta) meaning alpha*a + beta*m, for the exponents of T(f)(X^3) (before /3)
from collections import Counter
E=[(0,0),(1,0),(0,1),(-1,2),(0,2)]
def res(f,ra,rm): return (f[0]*ra+f[1]*rm)%3
def show(f):
    a,b=f; s=[]
    if b: s.append(f"{b}m" if b!=1 else "m")
    if a: s.append(("+" if a>0 and s else "")+(f"{a}a" if abs(a)!=1 else ("a" if a==1 else "-a")))
    return "".join(s) if s else "0"
for ra in range(3):
  for rm in range(3):
    if ra==rm==0: continue
    cls=[[e for e in E if res(e,ra,rm)==i] for i in range(3)]
    c=Counter()
    for S in cls:
        for x in S:
            for y in S: c[(2*x[0]+y[0],2*x[1]+y[1])]+=1
    for x in cls[0]:
        for y in cls[1]:
            for z in cls[2]: c[(x[0]+y[0]+z[0],x[1]+y[1]+z[1])]+=1
    odd=sorted((f for f,v in c.items() if v%2), key=lambda f:(f[1],f[0]))
    sizes=[len(S) for S in cls]
    # max coefficient difference in a
    al=[f[0] for f in c]; 
    print((ra,rm),"class sizes",sizes,"#terms",sum(c.values()),"odd:",len(odd),"a-coef range",min(al),max(al),
          "  exps/3:", ", ".join("("+show(f)+")/3" for f in odd))
