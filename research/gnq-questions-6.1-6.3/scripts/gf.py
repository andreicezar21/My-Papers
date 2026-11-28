"""GF(2^m) arithmetic with numpy log/exp tables (m <= 26)."""
import numpy as np
from sympy import factorint


def clmul_mod(a, b, poly, m):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> m:
            a ^= poly
    return r


def is_primitive(poly, m):
    N = (1 << m) - 1
    def pw(e):
        r, b = 1, 2
        while e:
            if e & 1:
                r = clmul_mod(r, b, poly, m)
            b = clmul_mod(b, b, poly, m)
            e >>= 1
        return r
    if pw(N) != 1:
        return False
    return all(pw(N // p) != 1 for p in factorint(N))


def find_prim(m):
    # search low weight polys x^m + ... + 1
    cands = []
    for a in range(1, m):
        cands.append((1 << m) | (1 << a) | 1)
    for a in range(1, m):
        for b in range(a + 1, m):
            for c in range(b + 1, m):
                cands.append((1 << m) | (1 << a) | (1 << b) | (1 << c) | 1)
    for p in cands:
        if is_primitive(p, m):
            return p
    raise ValueError


class GF:
    def __init__(self, m):
        self.m = m
        self.N = (1 << m) - 1
        self.poly = find_prim(m)
        exp = np.zeros(2 * self.N + 2, dtype=np.int64)
        x = 1
        # vectorised generation by blocks
        blk = [1]
        cur = np.array([1], dtype=np.int64)
        exp_list = cur
        while len(exp_list) < self.N:
            L = len(exp_list)
            # multiply exp_list by x^L
            xl = int(exp_list[-1])
            xl = clmul_mod(xl, 2, self.poly, m)  # x^L
            nxt = self._vmul_const(exp_list, xl)
            exp_list = np.concatenate([exp_list, nxt])
        exp_list = exp_list[:self.N]
        exp[:self.N] = exp_list
        exp[self.N:2 * self.N] = exp_list
        self.exp = exp
        log = np.zeros(self.N + 1, dtype=np.int64)
        log[exp_list] = np.arange(self.N)
        log[0] = -1
        self.log = log
        assert len(np.unique(exp_list)) == self.N

    def _vmul_const(self, arr, c):
        r = np.zeros_like(arr)
        a = arr.copy()
        m = self.m
        for i in range(m):
            if (c >> i) & 1:
                r ^= a
            a <<= 1
            hi = (a >> m) & 1
            a ^= hi * self.poly
        return r

    def mul(self, a, b):
        a = np.asarray(a, dtype=np.int64); b = np.asarray(b, dtype=np.int64)
        la = self.log[a]; lb = self.log[b]
        r = self.exp[(la + lb) % self.N]
        return np.where((a == 0) | (b == 0), 0, r)

    def pow(self, a, n):
        a = np.asarray(a, dtype=np.int64)
        if n == 0:
            return np.ones_like(a)
        la = self.log[a]
        r = self.exp[(la * (n % self.N)) % self.N]
        return np.where(a == 0, 0, r)

    def inv(self, a):
        a = np.asarray(a, dtype=np.int64)
        la = self.log[a]
        r = self.exp[(-la) % self.N]
        return np.where(a == 0, 0, r)

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def frob(self, a, k):  # a^(2^k)
        return self.pow(a, pow(2, k, self.N) if self.N > 1 else 1)

    def elements(self):
        return np.arange(self.N + 1, dtype=np.int64)

    def subfield(self, d):
        """elements of GF(2^d) inside GF(2^m)"""
        assert self.m % d == 0
        x = self.elements()
        return x[self.frob(x, d) == x]
