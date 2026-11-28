import numpy as np, sys
from gf import GF


def g_values(F, q, n):
    """values of g_{n,q} on all of F via recurrence g_n = x g_{n-q} + g_{n-q+1}."""
    x = F.elements()
    from collections import deque
    win = {}
    zero = np.zeros_like(x)
    one = np.ones_like(x)
    vals = [zero] * (q - 1) + [one]  # g_0..g_{q-1}
    # keep full list but drop old ones
    store = {i: v for i, v in enumerate(vals)}
    for j in range(q, n + 1):
        store[j] = F.mul(x, store[j - q]) ^ store[j - q + 1]
        store.pop(j - q, None)
    return store[n]


def S(F, s, x, j):
    r = np.zeros_like(x)
    y = x.copy()
    for i in range(j):
        r ^= y
        y = F.frob(y, s)
    return r


def forms(F, s, e, x):
    q = 1 << s
    k = e // 2
    u = S(F, s, x, k)
    T = S(F, s, x, e)
    g1 = x ^ u ^ T ^ F.mul(T, F.pow(u, q - 1))
    g3 = x ^ u ^ F.mul(T, F.pow(T ^ u, q - 1))
    return g1, g3


if __name__=='__main__':
 for (s, e) in [(2, 4), (2, 6), (3, 4), (2, 2), (3, 2), (4, 2)]:
     q = 1 << s; k = e // 2
     F = GF(s * e)
     x = F.elements()
     n1 = (q - 1) + (q - 1) * q**k + q**e
     n3 = 1 + (q - 1) * q**k + (q - 1) * q**e
     G1 = g_values(F, q, n1)
     G3 = g_values(F, q, n3)
     f1, f3 = forms(F, s, e, x)
     print(q, e, n1, n3, (G1 == f1).all(), (G3 == f3).all(),
           'PP1', len(np.unique(G1)) == len(x), 'PP3', len(np.unique(G3)) == len(x))
