import flint, random
from cube_odd_lib import C3
from sympy import factorint, primerange, n_order
def supp(p):  # p: nmod_poly over F2
    return tuple(i for i,c in enumerate(p.coeffs()) if int(c))
def phi_factors(r):
    # Phi_r over F2 = (X^r-1)/(X-1)
    X=flint.nmod_poly([0,1],2)
    P=(X**r-1)//(X-1)
    return [f for f,e in P.factor()[1]]
# 1) cubing lemma: for random primes r (r!=3), check C3(supp M_zeta) == supp M_{zeta^3}
#    Using factors: M_zeta = f, M_{zeta^3} = the factor g with g | f-transform... compute via resultant-free method:
#    zeta^3 is a root of g iff g(X^3) mod f == 0.
X=flint.nmod_poly([0,1],2)
def compose_pow(g,k):
    c=g.coeffs(); out=[0]*(k*(len(c)-1)+1)
    for i,a in enumerate(c): out[k*i]=int(a)
    return flint.nmod_poly(out,2)
bad=0; tested=0
for r in list(primerange(5,400)):
    fs=phi_factors(r)
    for f in fs:
        g=[h for h in fs if (compose_pow(h,3) % f)==0]
        assert len(g)==1
        tested+=1
        if C3(supp(f))!=supp(g[0]): bad+=1
print("cubing lemma checked on",tested,"factors; mismatches:",bad)
# 2) prime certificates
for r in (17,23,89,127,7,31,73,5,3):
    fs=phi_factors(r); w=sorted(len(supp(f)) for f in fs)
    print("r=%d ord=%d #factors=%d weights=%s max=%d"%(r,n_order(2,r),len(fs),sorted(set(w)),max(w)))
