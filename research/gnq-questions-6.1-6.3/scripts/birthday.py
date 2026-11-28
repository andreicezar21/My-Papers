"""Birthday search for collisions of the Q6.3 (e=4) map Phi3 on
B = {(al,x) in F_q^2 : Tr al = 1, Tr x = e2(al)}.  Uses only F_q arithmetic."""
import numpy as np, sys, time, json
from gf import GF


def run(s, batch=1 << 20, maxbatches=64, seed=0):
    F = GF(s)
    rng = np.random.default_rng(seed)
    m = F.mul
    sq = lambda z: m(z, z)

    def tr(z):
        t = np.zeros_like(z); y = z.copy()
        for j in range(s):
            t ^= y; y = sq(y)
        return t

    def e2(z):
        t = np.zeros_like(z); P = np.zeros_like(z); y = z.copy()
        for j in range(s):
            t ^= m(y, P); P ^= y; y = sq(y)
        return t

    keys = []; pts = []
    for b in range(maxbatches):
        al = rng.integers(0, 1 << s, batch, dtype=np.int64)
        x = rng.integers(0, 1 << s, batch, dtype=np.int64)
        ok = (tr(al) == 1) & (tr(x) == e2(al))
        al = al[ok]; x = x[ok]
        N = sq(x) ^ m(al, x) ^ m(al, sq(al)); D = N ^ x
        good = D != 0
        al, x, N, D = al[good], x[good], N[good], D[good]
        P = F.div(N ^ sq(al), D)
        Q = F.div(m(al, x), D)                     # Q6.3
        A = al ^ P ^ sq(P)
        X = x ^ Q ^ sq(Q) ^ m(al, P) ^ m(al ^ 1, sq(P)) ^ m(sq(P), P)
        keys.append((A << s) | X); pts.append((al << s) | x)
        K_ = np.concatenate(keys); P_ = np.concatenate(pts)
        order = np.argsort(K_, kind='stable')
        Ks = K_[order]; Ps = P_[order]
        same = (Ks[1:] == Ks[:-1]) & (Ps[1:] != Ps[:-1])
        idx = np.nonzero(same)[0]
        if len(idx):
            i = idx[0]
            p1, p2, img = int(Ps[i]), int(Ps[i + 1]), int(Ks[i])
            mask = (1 << s) - 1
            return dict(s=s, poly=F.poly, p1=(p1 >> s, p1 & mask), p2=(p2 >> s, p2 & mask),
                        image=(img >> s, img & mask), samples=int(len(K_)))
    return None


if __name__ == '__main__':
    out = []
    for s in [int(a) for a in sys.argv[1:]]:
        t = time.time()
        r = run(s)
        print(s, r, f'{time.time()-t:.1f}s', flush=True)
        out.append(r)
    json.dump(out, open('birthday_%s.json' % '_'.join(sys.argv[1:]), 'w'))
