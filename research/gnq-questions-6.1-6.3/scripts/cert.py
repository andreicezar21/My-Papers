"""Turn a B-model collision into an explicit collision x != x' of g_{n,q}
(Q6.3, e=4) on F_{q^4}, verified with the paper's S-formula, independent of
all reductions.  Pure Python big-int GF(2^m) arithmetic."""
import json, sys, random
sys.setrecursionlimit(10000)
from gf import find_prim


class Fld:
    def __init__(self, m, poly=None):
        self.m = m; self.poly = poly or find_prim(m)
    def mul(self, a, b):
        r = 0; m = self.m; p = self.poly
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> m: a ^= p
        return r
    def pw(self, a, e):
        r = 1
        while e:
            if e & 1: r = self.mul(r, a)
            a = self.mul(a, a); e >>= 1
        return r
    def inv(self, a):
        return self.pw(a, (1 << self.m) - 2)


def solve_linear(Fd, f, target, m):
    """solve f(z)=target for F2-linear f on GF(2^m); return one solution or None and kernel basis"""
    cols = [f(1 << i) for i in range(m)]
    # gaussian elimination: find combination of cols equal to target
    rows = []  # (vector, combination)
    basis = {}
    for i, c in enumerate(cols):
        comb = 1 << i
        v = c
        while v:
            h = v.bit_length() - 1
            if h in basis:
                bv, bc = basis[h]; v ^= bv; comb ^= bc
            else:
                basis[h] = (v, comb); break
        else:
            rows.append(comb)  # kernel element
    v = target; comb = 0
    while v:
        h = v.bit_length() - 1
        if h not in basis: return None, rows
        bv, bc = basis[h]; v ^= bv; comb ^= bc
    return comb, rows


def certify(rec):
    s = rec['s']; q = 1 << s; m = 4 * s
    Fq = Fld(s, rec['poly']); F = Fld(m)
    # embed F_q: find root of Fq.poly in F lying in subfield
    # subfield elements: x^(q)=x ; pick generator g of F, beta = g^((2^m-1)/(q-1)) generates F_q^*
    N = (1 << m) - 1
    # find a root of the minimal polynomial Fq.poly
    def evalpoly(P, z):
        r = 0; acc = 1; i = 0
        while P >> i:
            if (P >> i) & 1: r ^= acc
            acc = F.mul(acc, z); i += 1
        return r
    beta = F.pw(2, N // (q - 1))  # generator of F_q^* (2 = 'x' assumed primitive)
    root = None; z = beta
    if evalpoly(Fq.poly, beta) == 0:
        root = beta
    for _ in range(0 if root else q - 1):
        if evalpoly(Fq.poly, z) == 0: root = z; break
        z = F.mul(z, beta)
    assert root is not None
    def emb(c):
        r = 0; acc = 1
        for i in range(s):
            if (c >> i) & 1: r ^= acc
            acc = F.mul(acc, root)
        return r
    sig = lambda z, i=1: F.pw(z, pow(q, i))
    def S(z, j):
        r = 0; y = z
        for _ in range(j): r ^= y; y = sig(y)
        return r
    wp = lambda z: F.mul(z, z) ^ z
    def g3(xx):  # paper's S-formula for Q6.3 with e=4, k=2
        S3 = S(xx, 3); S4 = S(xx, 4); S2 = S(xx, 2)
        return sig(S3, 2) ^ S4 ^ F.mul(S4, F.pw(sig(S2, 2), q - 1))
    def lift(al_c, x_c):
        al = emb(al_c); xb = emb(x_c)
        r, _ = solve_linear(F, wp, al, m)
        # choose root in F_{q^2}
        for cand in (r, r ^ 1):
            if sig(cand, 2) == cand: r = cand; break
        else:
            raise ValueError('no root in Fq2')
        a = xb ^ F.mul(al, r)
        L = 0; y = a
        for _ in range(s): L ^= y; y = F.mul(y, y)
        if L != r:
            raise ValueError('L(a)!=r')
        v, _ = solve_linear(F, wp, a, m)
        assert sig(v, 2) == v ^ 1, 'v not in U1'
        lam = 1 ^ S(F.mul(sig(v), F.inv(v)), 4)
        return v, lam
    v1, l1 = lift(*rec['p1']); v2, l2 = lift(*rec['p2'])
    f = lambda z: z ^ sig(z)
    u1 = F.mul(l2, v1)
    x1, _ = solve_linear(F, f, u1, m)
    for j in range(4):   # the class collision fixes v2 only up to its sigma-orbit
        w2 = sig(v2, j)
        u2 = F.mul(l1, w2)
        x2, _ = solve_linear(F, f, u2, m)
        c = g3(x1) ^ g3(x2)
        if sig(c) == c: break
    else:
        raise AssertionError('no orbit representative gives difference in F_q')
    x2 ^= c
    ok = g3(x1) == g3(x2) and x1 != x2
    return dict(s=s, field_poly=F.poly, x=x1, x_prime=x2, g=g3(x1), ok=ok)


if __name__ == '__main__':
    recs = []
    for fn in sys.argv[1:]:
        recs += [r for r in json.load(open(fn)) if r]
    res = []
    for r in recs:
        c = certify(r)
        print(c['s'], c['ok'], hex(c['x']), hex(c['x_prime']), flush=True)
        res.append(c)
    json.dump(res, open('certificates.json', 'w'), indent=1)
