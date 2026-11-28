"""Collision certificates for Q6.3 at e=4 for larger s (table-free arithmetic).
1. Build F = GF(2^{4s}) (Python ints); beta = generator of F_q^* inside F; P = minpoly(beta) over F_2.
2. Work in F_q = F_2[X]/(P) with vectorised carry-less arithmetic (numpy, s <= 31).
3. Sample points of one alpha'-fibre of the (alpha,x)-model, find two with equal Phi3-image.
4. Lift to x != x' in F with g3(x) = g3(x') (paper's S-formula), exactly as in cert.py."""
import numpy as np, sys, json, time
from cert import Fld, solve_linear
from gf import find_prim


class VF:  # vectorised GF(2^s) with modulus P (irreducible), s <= 31
    def __init__(self, s, P):
        self.s = s; self.P = P
    def mul(self, a, b):
        a = np.asarray(a, dtype=np.uint64).copy(); b = np.asarray(b, dtype=np.uint64)
        r = np.zeros(np.broadcast(a, b).shape, dtype=np.uint64)
        a = np.broadcast_to(a, r.shape).copy(); b = np.broadcast_to(b, r.shape)
        s = self.s; P = np.uint64(self.P); one = np.uint64(1)
        for i in range(s):
            r ^= np.where((b >> np.uint64(i)) & one, a, np.uint64(0))
            a <<= one
            a ^= np.where((a >> np.uint64(s)) & one, P, np.uint64(0))
        return r
    def sq(self, a): return self.mul(a, a)
    def inv(self, a):
        e = (1 << self.s) - 2; r = np.ones_like(np.asarray(a, dtype=np.uint64)); b = np.asarray(a, dtype=np.uint64)
        while e:
            if e & 1: r = self.mul(r, b)
            b = self.sq(b); e >>= 1
        return r
    def div(self, a, b): return self.mul(a, self.inv(b))
    def tr(self, a):
        t = np.zeros_like(a); y = a.copy()
        for _ in range(self.s): t ^= y; y = self.sq(y)
        return t
    def e2(self, a):
        t = np.zeros_like(a); Pp = np.zeros_like(a); y = a.copy()
        for _ in range(self.s): t ^= self.mul(y, Pp); Pp ^= y; y = self.sq(y)
        return t


def minpoly_of_beta(s):
    m = 4 * s; F = Fld(m); N = (1 << m) - 1
    beta = F.pw(2, N // ((1 << s) - 1))
    # find dependency among 1, beta, ..., beta^s over F_2
    pows = [1]
    for _ in range(s): pows.append(F.mul(pows[-1], beta))
    # gaussian elimination to find combination summing to zero with beta^s coefficient 1
    basis = {}
    for i, v in enumerate(pows[:s]):
        comb = 1 << i; w = v
        while w:
            h = w.bit_length() - 1
            if h in basis: bw, bc = basis[h]; w ^= bw; comb ^= bc
            else: basis[h] = (w, comb); break
        else:
            raise ValueError('beta has degree < s')
    w = pows[s]; comb = 1 << s
    while w:
        h = w.bit_length() - 1
        bw, bc = basis[h]; w ^= bw; comb ^= bc
    return F, beta, comb  # comb = minimal polynomial bits


def find_collision(s, Pq, nsample=1 << 15, seed=0):
    V = VF(s, Pq); rng = np.random.default_rng(seed)
    q = 1 << s
    while True:
        alp = np.uint64(rng.integers(1, q))
        if int(V.tr(np.array([alp], dtype=np.uint64))[0]) == 1: break
    # theta with trace 1 for solving z^2+z=c
    th = 1
    while int(V.tr(np.array([th], dtype=np.uint64))[0]) != 1: th += 1
    thp = [np.uint64(th)]
    for _ in range(s - 1): thp.append(V.sq(np.array([thp[-1]], dtype=np.uint64))[0])
    def solve_wp(c):
        z = np.zeros_like(c); cp = c.copy()
        for i in range(s):
            coef = np.uint64(0)
            for j in range(i + 1, s): coef ^= thp[j]
            z ^= V.mul(cp, coef); cp = V.sq(cp)
        return z
    pts_al = []; pts_x = []
    for rnd in range(20):
        g = rng.integers(1, q, nsample).astype(np.uint64)
        al = alp ^ V.sq(g) ^ g
        A1 = al ^ np.uint64(1); A12 = V.sq(A1)
        ok = A1 != 0
        g, al, A1, A12 = g[ok], al[ok], A1[ok], A12[ok]
        B = V.div(V.mul(A1, g) ^ np.uint64(1), A12); C = V.div(V.mul(g, V.mul(al, g) ^ np.uint64(1)), A12)
        ok = B != 0; g, al, B, C = g[ok], al[ok], B[ok], C[ok]
        c = V.div(C, V.sq(B)); solv = V.tr(c) == 0
        g, al, B, c = g[solv], al[solv], B[solv], c[solv]
        z = solve_wp(c)
        for zr in (z, z ^ np.uint64(1)):
            d = V.mul(B, zr); den = g ^ d; ok = den != 0
            x = V.div(V.mul(d[ok], V.sq(al[ok])), den[ok])
            keep = V.tr(x) == V.e2(al[ok])
            pts_al.append(al[ok][keep]); pts_x.append(x[keep])
        AL = np.concatenate(pts_al); X = np.concatenate(pts_x)
        key = (AL << np.uint64(s)) | X
        key, idx = np.unique(key, return_index=True); AL, X = AL[idx], X[idx]
        N = V.sq(X) ^ V.mul(AL, X) ^ V.mul(AL, V.sq(AL)); D = N ^ X
        Pp = V.div(N ^ V.sq(AL), D)
        A = AL ^ Pp ^ V.sq(Pp)
        assert (A == alp).all()
        Q = V.div(V.mul(AL, X), D)
        X3 = X ^ Q ^ V.sq(Q) ^ V.mul(AL, Pp) ^ V.mul(AL ^ np.uint64(1), V.sq(Pp)) ^ V.mul(V.sq(Pp), Pp)
        order = np.argsort(X3, kind='stable'); Xs = X3[order]
        dup = np.nonzero(Xs[1:] == Xs[:-1])[0]
        if len(dup):
            i, j = order[dup[0]], order[dup[0] + 1]
            return dict(s=s, poly=int(Pq), alpha_prime=int(alp), p1=(int(AL[i]), int(X[i])),
                        p2=(int(AL[j]), int(X[j])), image=(int(alp), int(X3[i])), fibre_points_sampled=int(len(AL)))
    return None


if __name__ == '__main__':
    out = []
    from cert import certify
    for s in [int(a) for a in sys.argv[1:]]:
        t = time.time()
        F, beta, P = minpoly_of_beta(s)
        rec = find_collision(s, P)
        print(s, rec, f'{time.time()-t:.1f}s', flush=True)
        c = certify(rec)
        print('   certificate ok:', c['ok'], f'{time.time()-t:.1f}s', flush=True)
        out.append(c)
    json.dump(out, open('certificates_big_%s.json' % '_'.join(sys.argv[1:]), 'w'), indent=1)
