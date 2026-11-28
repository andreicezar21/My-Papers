"""
Rigorous parametric analysis of the iterated cubing transform over F_2.

Setting.  f in F_2[X] with support E = {0} u {v_1,...,v_n}, 0<v_1<...<v_n = d.
(n=2: trinomials, n=4: pentanomials.)  The cubing transform C3 sends the support
of f to the support of G, where G(X^3) = f0^3+f1^3+f2^3+f0 f1 f2 (f_i = part of
f with exponents = i mod 3).  If f = M_zeta with ord(zeta) prime r != 3, then
G = M_{zeta^3}.

Every exponent occurring at any level is a rational linear functional of v.
We enumerate, by exact linear algebra, every point v (primitive, in the open
order cone) and every family (rational subspace W) on which the iterated
transform keeps weight in {3,5}.  Lines contribute only their primitive point.
Output: a finite list of points to check directly + any unresolved families.
"""
from fractions import Fraction as Fr
from itertools import product
from math import gcd
from functools import reduce
import sys
import numpy as np
from scipy.optimize import linprog

# ---------- exact linear algebra helpers ----------
def int_kernel(h):
    """h: list of Fractions (length k). Return k x (k-1) integer matrix K (list of columns)
    whose columns form a basis of the lattice {t in Z^k : h.t = 0}."""
    k = len(h)
    den = reduce(lambda a, b: a * b // gcd(a, b), [x.denominator for x in h], 1)
    a = [int(x * den) for x in h]
    # column operations: maintain unimodular U (k x k) with a*U = [g,0,...,0]
    U = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    a = a[:]
    def colop_swap(i, j):
        a[i], a[j] = a[j], a[i]
        for r in range(k):
            U[r][i], U[r][j] = U[r][j], U[r][i]
    def colop_sub(i, j, q):  # col_i -= q * col_j
        a[i] -= q * a[j]
        for r in range(k):
            U[r][i] -= q * U[r][j]
    # Euclid on entries to put gcd in position 0
    while True:
        nz = [i for i in range(k) if a[i] != 0]
        if len(nz) <= 1:
            break
        p = min(nz, key=lambda i: abs(a[i]))
        for i in nz:
            if i != p:
                colop_sub(i, p, a[i] // a[p])
    nz = [i for i in range(k) if a[i] != 0]
    assert len(nz) == 1, "zero hyperplane"
    if nz[0] != 0:
        colop_swap(0, nz[0])
    cols = [[U[r][j] for r in range(k)] for j in range(1, k)]
    return cols  # list of k-1 columns, each length k

def rref_key(rows):
    M = [[Fr(x) for x in r] for r in rows]
    m, n = len(M), len(M[0])
    piv = 0
    for c in range(n):
        p = next((i for i in range(piv, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[piv], M[p] = M[p], M[piv]
        pv = M[piv][c]
        M[piv] = [x / pv for x in M[piv]]
        for i in range(m):
            if i != piv and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[piv])]
        piv += 1
    return tuple(tuple(r) for r in M[:piv])

# ---------- families ----------
# A family: B = list of basis vectors (each length n, ints): v = sum t_j B[j].
# Forms are stored as functionals on t-coordinates: tuple of Fractions length k.

def cone_feasible(B, n):
    """Does span(B) meet the open cone 0<v_1<...<v_n ?"""
    k = len(B)
    Bm = np.array(B, dtype=float).T  # n x k
    # rows of constraints: v_1 >= s, v_{i+1}-v_i >= s
    G = [Bm[0]] + [Bm[i + 1] - Bm[i] for i in range(n - 1)]
    A_ub = [list(-g) + [1.0] for g in G]  # -g.t + s <= 0
    b_ub = [0.0] * len(G)
    c = [0.0] * k + [-1.0]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(-1, 1)] * k + [(None, 1)], method="highs")
    return res.status == 0 and -res.fun > TOL

def pullback(form, K):
    """form on t (len k); t = K s with K given as list of columns -> form on s."""
    return tuple(sum(form[i] * col[i] for i in range(len(form))) for col in K)

def compose_basis(B, K):
    n = len(B[0])
    return [[sum(col[j] * B[j][i] for j in range(len(B))) for i in range(n)] for col in K]

def odd_forms(terms):
    cnt = {}
    for t in terms:
        cnt[t] = cnt.get(t, 0) + 1
    return [t for t, c in cnt.items() if c % 2]

TOL = 1e-9
POINTS = set()
UNRESOLVED = []
STATS = {"families": 0, "arrangements": 0}

def eval_form(form, t):
    return sum(f * x for f, x in zip(form, t))

def arrangement(level, B, terms, cong, n, maxlevel, memo=None):
    """All points/families in span(B) where #odd-classes(terms) in {3,5}."""
    STATS["arrangements"] += 1
    if memo is None:
        memo = set()
    key = rref_key(B)
    if key in memo:
        return
    memo.add(key)
    if not cone_feasible(B, n):
        return
    k = len(B)
    Psi = odd_forms(terms)
    if k == 1:
        for sgn in (1, -1):
            v = tuple(sgn * x for x in B[0])
            if all(x > 0 for x in v) and all(v[i] < v[i + 1] for i in range(n - 1)):
                POINTS.add(v)
        return
    if len(Psi) in (3, 5):
        process_family(level, B, Psi, cong, n, maxlevel)
    seen_h = set()
    for i in range(len(Psi)):
        for j in range(i + 1, len(Psi)):
            h = tuple(a - b for a, b in zip(Psi[i], Psi[j]))
            # normalise h up to scalar
            nzf = next(x for x in h if x != 0)
            hn = tuple(x / nzf for x in h)
            if hn in seen_h:
                continue
            seen_h.add(hn)
            K = int_kernel(list(h))
            B2 = compose_basis(B, K)
            terms2 = [pullback(t, K) for t in terms]
            arrangement(level, B2, terms2, cong, n, maxlevel, memo)

def process_family(level, B, Psi, cong, n, maxlevel):
    """Generic points of span(B) have level-`level` support given by forms Psi (on t)."""
    STATS["families"] += 1
    if level >= maxlevel:
        UNRESOLVED.append((level, B, Psi, cong))
        return
    M, v0 = cong
    Mn = 3 ** (level + 1)
    k = len(B)
    for c in product(range(Mn), repeat=k):
        v = [sum(c[j] * B[j][i] for j in range(k)) for i in range(n)]
        if any((v[i] - v0[i]) % M for i in range(n)):
            continue
        vals = [eval_form(f, c) for f in Psi]
        if any(x.denominator != 1 for x in vals):
            continue
        res = [int(x) % 3 for x in vals]
        cls = [[Psi[i] for i in range(len(Psi)) if res[i] == r] for r in range(3)]
        terms = []
        for S in cls:
            for x in S:
                for y in S:
                    terms.append(tuple((2 * a + b) / 3 for a, b in zip(x, y)))
        for x in cls[0]:
            for y in cls[1]:
                for z in cls[2]:
                    terms.append(tuple((a + b + cc) / 3 for a, b, cc in zip(x, y, z)))
        arrangement(level + 1, B, terms, (Mn, tuple(x % Mn for x in v)), n, maxlevel)

def run(n, maxlevel):
    B = [[1 if i == j else 0 for i in range(n)] for j in range(n)]
    # level-0 support: exponents 0, v_1..v_n as forms on t (= v)
    Psi0 = [tuple(Fr(0) for _ in range(n))] + [tuple(Fr(1 if i == j else 0) for i in range(n)) for j in range(n)]
    process_family(0, B, Psi0, (1, tuple([0] * n)), n, maxlevel)

if __name__ == "__main__":
    n = int(sys.argv[1]); maxlevel = int(sys.argv[2])
    if len(sys.argv) > 3: TOL = float(sys.argv[3])
    run(n, maxlevel)
    print("n =", n, "maxlevel =", maxlevel, STATS)
    print("points:", len(POINTS), "max last coord:", max((p[-1] for p in POINTS), default=None))
    print("unresolved families:", len(UNRESOLVED))
    for u in UNRESOLVED[:20]:
        print("  level", u[0], "basis", u[1], "cong", u[3])
    import pickle
    pickle.dump((sorted(POINTS), UNRESOLVED), open(f"fam_n{n}_L{maxlevel}.pkl", "wb"))
