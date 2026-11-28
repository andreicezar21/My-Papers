"""Enumerate one alpha'-fibre of Phi1 (= of Phi3) on B and look for collisions of Phi3 inside it.
Fibre points: g in F_q, al = al' + g^2 + g, delta root of
  (al+1)^2 d^2 + ((al+1) g + 1) d + g (al g + 1) = 0,  x = d al^2/(g + d),  Tr x = e2(al);
plus the g = 0 point (x = al'^2).  Collisions are re-checked with the B-model map Phi."""
import numpy as np, sys, json, time
from gf import GF


def run(s, seed=1):
    F = GF(s); m = F.mul; sq = lambda z: m(z, z)
    rng = np.random.default_rng(seed)
    def tr(z):
        t = np.zeros_like(z); y = z.copy()
        for _ in range(s): t ^= y; y = sq(y)
        return t
    def e2(z):
        t = np.zeros_like(z); P = np.zeros_like(z); y = z.copy()
        for _ in range(s): t ^= m(y, P); P ^= y; y = sq(y)
        return t
    # theta with Tr theta = 1
    th = 1
    while int(tr(np.array([th]))[0]) != 1: th += 1
    thp = [th]
    for _ in range(s - 1): thp.append(int(sq(np.array([thp[-1]]))[0]))
    def solve_wp(c):  # one root of z^2+z=c (assumes Tr c = 0)
        z = np.zeros_like(c); cp = c.copy()
        for i in range(s):
            coef = 0
            for j in range(i + 1, s): coef ^= thp[j]
            z ^= m(cp, np.full_like(c, coef)); cp = sq(cp)
        return z
    test = rng.integers(0, 1 << s, 1000); test = test[tr(test) == 0]
    zz = solve_wp(test); assert ((sq(zz) ^ zz) == test).all()
    Fq = F.elements()
    while True:
        alp = int(rng.integers(1, 1 << s))
        if int(tr(np.array([alp]))[0]) == 1: break
    g = Fq[1:]
    al = alp ^ sq(g) ^ g
    A1 = al ^ 1; A12 = sq(A1)
    B = F.div(m(A1, g) ^ 1, A12); C = F.div(m(g, m(al, g) ^ 1), A12)
    pts = []
    nz = (A1 != 0) & (B != 0)
    c = F.div(C[nz], sq(B[nz]))
    solv = tr(c) == 0
    z = solve_wp(c[solv]); Bn = B[nz][solv]; gg = g[nz][solv]; aa = al[nz][solv]
    for zr in (z, z ^ 1):
        d = m(Bn, zr)
        den = gg ^ d; ok = den != 0
        x = F.div(m(d[ok], sq(aa[ok])), den[ok])
        keep = tr(x) == e2(aa[ok])
        pts.append(np.stack([aa[ok][keep], x[keep]], 1))
    # g = 0 point
    x0 = sq(np.array([alp]))
    if int(tr(x0)[0]) == int(e2(np.array([alp]))[0]):
        pts.append(np.array([[alp, int(x0[0])]]))
    P = np.unique(np.concatenate(pts), axis=0)
    al, x = P[:, 0], P[:, 1]
    # B-model maps
    N = sq(x) ^ m(al, x) ^ m(al, sq(al)); D = N ^ x
    Pp = F.div(N ^ sq(al), D)
    A = al ^ Pp ^ sq(Pp)
    out = {}
    for which in (1, 3):
        Q = F.div(m(al ^ (1 if which == 1 else 0), x), D) if which == 1 else F.div(m(al, x), D)
        X = x ^ Q ^ sq(Q) ^ m(al, Pp) ^ m(al ^ 1, sq(Pp)) ^ m(sq(Pp), Pp)
        out[which] = (A, X)
    A1_, X1_ = out[1]; A3_, X3_ = out[3]
    assert (A1_ == alp).all(), 'fibre points do not map to alpha_prime'
    res = dict(s=s, poly=F.poly, alpha_prime=alp, fibre_size=len(al), q_over_2=(1 << s) // 2,
               phi1_injective_on_fibre=len(np.unique(X1_)) == len(X1_))
    order = np.argsort(X3_, kind='stable'); Xs = X3_[order]
    idx = np.nonzero(Xs[1:] == Xs[:-1])[0]
    res['phi3_collisions_in_fibre'] = int(len(idx))
    if len(idx):
        i, j = order[idx[0]], order[idx[0] + 1]
        res['p1'] = (int(al[i]), int(x[i])); res['p2'] = (int(al[j]), int(x[j]))
    return res


if __name__ == '__main__':
    allr = []
    for s in [int(a) for a in sys.argv[1:]]:
        t = time.time(); r = run(s)
        print({k: v for k, v in r.items()}, f'{time.time()-t:.1f}s', flush=True)
        allr.append(r)
    json.dump(allr, open('fibre_%s.json' % '_'.join(sys.argv[1:]), 'w'))
