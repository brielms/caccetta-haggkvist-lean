"""Exact signed-product controls. Run on Colab with assertions enabled."""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm

import sympy as sp


def masks(A):
    return [frozenset(j for j in range(A.cols) if A[i, j]) for i in range(A.rows)]


def verify(A):
    n = len(masks(A))
    assert all((A**i).trace() == 0 for i in (1, 2, 3))
    assert min(sp.eye(n) + A + A.T + A**2) >= 1
    # Check that closing any pair under distinguishers gives all vertices.
    for x, y in combinations(range(n), 2):
        S = {x, y}
        while True:
            extra = {j for j in set(range(n)) - S
                     if len({(A[i, j], A[j, i]) for i in S}) > 1}
            if not extra:
                break
            S |= extra
        assert len(S) == n


def equalizer(A):
    n = A.rows
    u = (sp.eye(n) + 3*A).inv()*sp.ones(n, 1)
    assert min(u) > 0
    return u


def prices(A, w, v):
    n = A.rows
    O, I = masks(A), masks(A.T)
    result, all_prices = [], []
    for i in range(n):
        gaps = set(range(n)) - O[i] - I[i] - {i}

        def cost(S):
            return sum(w[k] for k in gaps.intersection(set().union(*(O[j] for j in S))))

        def subsets(S):
            return [set(T) for b in range(1, len(S)+1) for T in combinations(sorted(S), b)]

        # The maximum marginal cost per removed unit is exactly the
        # witness rate in SquareRate.Rates. Keep its whole witness set.
        h, R = {}, set(O[i])
        while R:
            total = cost(R)

            def ratio(T):
                return Q(total-cost(R-T), sum(v[j] for j in T))

            tests = subsets(R)
            T = max(tests, key=ratio)
            rate = ratio(T)
            assert rate > 0
            assert all(cost(R)-cost(R-B) <= rate*sum(v[j] for j in B) for B in tests)
            for j in T:
                h[j] = rate
            R -= T
        assert sum(v[j]*h[j] for j in O[i]) == cost(O[i])
        p = {k: max([Q(0)] + [1/h[j] for j in O[i] if k in O[j]]) for k in gaps}
        assert sum(p[k]*w[k] for k in gaps) == sum(v[j] for j in O[i])
        result.append([w[k]*(1-p[k]) if k in gaps else Q(0) for k in range(n)])
        all_prices += list(h.values())
    return result, min(all_prices)


def trace(Z, Y):
    return sum(Z[i][j]*Y[j][i] for i in range(len(Z)) for j in range(len(Z)))


def score(A, w, v):
    Z, floor = prices(A, w, v)
    Q1 = trace(Z, Z)
    E = sp.ones(A.rows) - sp.eye(A.rows) - A - A.T

    def form(M, x, y):
        return sum(x[i]*y[j] for i in range(A.rows) for j in range(A.rows) if M[i, j])

    assert Q1 + 2*form(A, w, v) <= form(E, w, w) + form(E, v, v)
    return Q1, floor


def split(A, u, w, x, y):
    def shift(v, z, s):
        p = [a+s*b for a, b in zip(v, z)]
        assert min(p) > 0 and sum(p) == sum(v)
        return p

    Z, Y = (prices(A, shift(u, x, s), shift(w, y, s))[0] for s in (1, -1))
    E = sp.ones(A.rows) - sp.eye(A.rows) - A - A.T
    x, y, u, w = map(sp.Matrix, (x, y, u, w))
    result = trace(Z, Y) + (x.T*E*x + y.T*E*y - 2*x.T*A*y)[0]
    assert 0 < result <= (u.T*E*u + w.T*E*w - 2*u.T*A*w)[0]
    print(A.rows, 'balanced split', result)


def transfer(v, i, j):
    z = [Q(0)] * len(v)
    z[i] = Q(9, 10)*min(v[i], v[j])
    z[j] = -z[i]
    return z


def run(g):
    n = len(g)
    A = sp.Matrix(n, n, lambda i, j: (g[i] >> int(j)) & 1)
    verify(A)
    x, y = equalizer(A), equalizer(A.T)
    scale = lcm(*(int(a.q) for a in list(x)+list(y)))
    x, y = ([int(a*scale) for a in z] for z in (x, y))
    assert sum(x) == sum(y) > scale
    dist = Q(sum((a-b)**2 for a,b in zip(x, y)), 3)
    if n == 9:
        z = transfer(x, 5, 8)
        split(A, x, x, z, z)
    if n == 12:
        z = [a+b for a, b in zip(transfer(x, 4, 7), transfer(x, 11, 1))]
        split(A, y, x, [0]*n, z)
    for D, w, u in ((A, x, y), (A.T, y, x)):
        ordinary, _ = score(D, w, w)
        mixed, price = score(D, u, w)
        print(n, 'single', ordinary, 'mixed', mixed, 'dist/3', dist, 'floor', price)
        assert mixed + dist >= 0
        if n == 9:
            assert ordinary < 0 < mixed
        if n == 12:
            assert mixed < 0 and price < Q(1, 2)


if __name__ == "__main__":
    run([78, 148, 136, 208, 288, 69, 130, 272, 33])
    run([14, 3076, 3592, 896, 7, 1041, 2065, 272, 114, 480, 200, 168])
