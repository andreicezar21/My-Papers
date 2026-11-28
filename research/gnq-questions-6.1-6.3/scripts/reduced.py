"""Reduced criterion on K = F_{q^k} (k even).
PP <=> lambda(a) != 0 on A and phi(a) = a + c + c^2 permutes A,
A = {a in K : Tr_{K/F2}(a) = 1}."""
import numpy as np
from gf import GF

_cache = {}
def getK(m):
    if m not in _cache:
        _cache[m] = GF(m)
    return _cache[m]


def reduced(s, k, which, K=None, a=None):
    q = 1 << s
    if K is None:
        K = getK(s * k)
    if a is None:
        x = K.elements()
        # absolute trace
        tr = np.zeros_like(x); y = x.copy()
        for i in range(s * k):
            tr ^= y; y = K.frob(y, 1)
        a = x[tr == 1]
    sig = lambda z, i=1: K.frob(z, s * i)
    r = np.zeros_like(a); y = a.copy()
    for j in range(s):
        r ^= y; y = K.frob(y, 1)
    rho = K.div(r, a)
    trrho = np.zeros_like(a); y = rho.copy()
    for i in range(k):
        trrho ^= y; y = sig(y)
    lam = 1 ^ trrho
    # W = sum_{i<k} sigma^i(1+rho) S_i(r)
    W = np.zeros_like(a); Si = np.zeros_like(a)
    sr = r.copy(); srho = 1 ^ rho
    for i in range(k):
        W ^= K.mul(srho, Si)
        Si ^= sr
        sr = sig(sr); srho = sig(srho)
    if which == 1:
        num = W ^ trrho
    else:
        num = W
    c = K.div(num, lam)
    phi = a ^ c ^ K.mul(c, c)
    return a, lam, c, phi


def is_pp_reduced(s, k, which):
    a, lam, c, phi = reduced(s, k, which)
    if (lam == 0).any():
        return False, 'lambda', int((lam == 0).sum())
    ok = len(np.unique(phi)) == len(a) and np.isin(phi, a).all()
    return ok, 'phi', len(a) - len(np.unique(phi))


if __name__ == '__main__':
    import sys
    from check_forms import forms
    for (s, e) in [(2, 4), (2, 8), (3, 4), (4, 4), (5, 4), (2, 12), (3, 8)]:
        k = e // 2
        F = GF(s * e)
        x = F.elements()
        f1, f3 = forms(F, s, e, x)
        b1 = len(np.unique(f1)) == len(x)
        b3 = len(np.unique(f3)) == len(x)
        r1 = is_pp_reduced(s, k, 1); r3 = is_pp_reduced(s, k, 3)
        print(1 << s, e, 'brute', b1, b3, 'reduced', r1, r3, flush=True)
