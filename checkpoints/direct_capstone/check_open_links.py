'''Exact checks of the two open-walk examples. Run on Colab with assertions enabled.'''
from fractions import Fraction as Q
from itertools import combinations
from math import lcm

import numpy as np
from scipy.optimize import linprog


SMALL = [30, 516, 232, 144, 1026, 2368, 280, 4384, 1, 492, 934, 347, 2419]
LARGE = [
    3986, 3972, 4056, 4081, 65312, 65346, 65409, 65296, 1044992, 1045504,
    1046528, 1044736, 16719872, 16728064, 16744448, 16715776, 267517952,
    267649024, 267911168, 267452416, 253755407, 255852559, 260046863,
    252706831, 33554687, 67109119, 134217983, 16777471,
]


def setup(rows):
    n = len(rows)
    A = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=np.int64)
    assert not any(A.diagonal()) and not (A * A.T).any()
    assert not ((A @ A) * A.T).any() and min(A.sum(1)) > 0
    I = np.eye(n, dtype=np.int64)
    assert (I + A + A.T + A @ A > 0).all()
    u, v = np.where(A)
    C = 2*A[u]*A[v] - A.T[v]*(1 - A[u] - I[u])
    return A, C, u, v, I[u] - I[v]


def prime(A):
    # Any module containing two vertices also contains every distinguisher.
    n = len(A)
    for a, b in combinations(range(n), 2):
        S = {a, b}
        while len(S) < n:
            add = {x for x in set(range(n)) - S
                   if len({(A[i, x], A[x, i]) for i in S}) > 1}
            assert add
            S |= add


def small():
    A, C, u, v, div = setup(SMALL)
    prime(A)
    assert not np.any(C[:, 10] > 0)
    w = [1, 45, 34, 34, 60, 17, 23, 34, 56, 1, 1, 1, 1]
    d = np.zeros(len(w), dtype=np.int64)
    for _ in range(4):
        z = np.full_like(d, 100000)
        np.minimum.at(z, u, C @ w + d[v])
        d = z
    assert list(d) == [31, 1, 1, 1, 1, 20, 2, 31, 31, 2, 11, 2, 3]

    # A different relaxation. Optimize total positive endpoint imbalance
    # per unit of arc mass. A primal and dual pair attain exactly 1/7.
    flow = {(0, 1): 1, (1, 2): 3, (2, 3): 1, (2, 5): 2, (3, 4): 2,
            (3, 7): 2, (4, 1): 2, (5, 8): 2, (7, 8): 2, (8, 0): 4}
    mu = np.array([flow.get(e, 0) for e in zip(u, v)])
    assert mu.sum() == 21 and max(mu @ C) <= 0
    assert np.maximum(mu @ div, 0).sum() == 3
    z = [0, 14, 8, 11, 20, 6, 8, 12, 9, 0, 0, 0, 0]
    h = [0, 12, 8, 28, 16, 20, 26, 16, 4, 8, 20, 28, 28]
    assert min(z) >= 0 and min(h) == 0 and max(h) == 28
    assert min(C @ z + div @ h) == 4
    print('Order 13 passes the unrestricted dual, fails four links, optimal imbalance 1/7.')


def certify_unit_columns(C):
    # The solver only proposes coefficients. Clear denominators, then
    # certify signs and every entry of the product in Python integers.
    for index, e in enumerate(np.eye(C.shape[1], dtype=np.int64)):
        lp = linprog(np.ones(len(C)), A_eq=C.T, b_eq=e)
        assert lp.success
        q = [Q(float(x)).limit_denominator(10**7) for x in lp.x]
        den = lcm(*(x.denominator for x in q))
        r = np.array([int(x * den) for x in q], dtype=object)
        assert min(r) >= 0
        assert np.array_equal(C.T.astype(object) @ r, e.astype(object) * den), index


def large():
    A, C, u, v, div = setup(LARGE)
    assert (C.max(axis=1) == 2).all()
    certify_unit_columns(C)
    w = [133840, 169288, 234976, 135576, 127904, 104608, 0, 58016] + [
        a for a in [73564, 66354, 54433, 18926, 51294] for _ in range(4)]
    h = [298636, 325404, 231212, 227740, 24340, 153700, 198836, 70932] + [
        a for a in [-31484, 96944, -71834, 0, -80200] for _ in range(4)]
    assert min(w) >= 0 and min(C @ w + div @ h) == 2088
    paths = [(1, 8, 17, 25, 4), (1, 9, 16, 27, 7),
             (1, 10, 19, 26, 4), (1, 11, 18, 24, 7)]
    r = {e: row for e, row in zip(zip(u, v), C)}
    assert max(sum(r[e] for p in paths for e in zip(p, p[1:]))) <= 0
    print('Order 28 has every unit column and passes four links, but fails stationarity.')


if __name__ == '__main__':
    small()
    large()
