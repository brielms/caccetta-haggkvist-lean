"""Exact deletion price calculations for DeletionFrame. Run on Colab."""

from itertools import combinations

import sympy as sp

DATA = [
    ("rect", [14,768,138,642,45,133,1041,322,1616,1120,53], [
        [0,192,213,105,0,182,0,132,264,141,271],
        [0,0,1350,950,0,150,0,1050,2100,399,1351],
        [0,0,0,1,1,0,0,1,1,0,0],
        [11,15,0,0,0,12,5,8,0,18,0],
        [0,0,4907,2146,0,4422,393,4869,9234,2016,5763],
        [10,5,24,0,0,0,0,33,30,0,36],
        [62046,90668,24435,39465,1686,48742,0,36972,72258,34455,115023],
        [3,6,0,7,0,4,0,0,12,0,10],
        [301,335,508,382,403,0,844,439,0,424,340],
        [0,0,0,10,0,44,15,36,27,0,30],
        [1011,92,0,1158,1842,717,0,2250,2658,772,0],
    ], 0, [0,5247,11979,4347,0,4824,872,7563,12510,6891,9217]),
    ("joint", [14,1796,264,640,41,133,1041,322,592,1120,52], [
        [0,28,10,37,7,1,10,7,0,21,0],
        [2513,0,1296,9483,0,0,6268,10941,4835,648,8266],
        [0,2346,0,8772,5653,631,4353,5427,4692,1630,6096],
        [0,25,0,0,16,9,0,25,0,9,16],
        [3,3,0,0,0,3,0,0,1,2,0],
        [11,0,36,42,49,0,22,96,56,0,18],
        [0,0,0,52,177,47,0,224,172,0,78],
        [7,15,0,0,12,8,3,0,15,0,0],
        [0,19,0,6,22,2,0,18,0,5,3],
        [196,0,0,980,1666,2721,540,3897,3161,0,1839],
        [0,0,4011,5853,3270,9957,5150,9570,7510,5379,0],
    ], 0, [0,900,47727,71121,3990,44949,59450,54690,30370,39003,0]),
]


def rectangle(A, p, skip=None):
    n = len(p)
    V = [j for j in range(n) if j != skip]
    for k in range(1, len(V)+1):
        for S in combinations(V, k):
            T = [j for j in V if all(A[i, j] for i in S)]
            assert sum(p[i] for i in S) + 3*sum(p[j] for j in T) <= sum(p)


def check(mode, rows, prices, i, other):
    n = len(rows)
    A = sp.Matrix(n, n, lambda j, k: (rows[j] >> int(k)) & 1)
    assert all(sp.trace(A**k) == 0 for k in range(1, 4))
    assert min(sp.eye(n)+A+A.T+A**2) >= 1
    H = sp.eye(n)+3*A-sp.ones(n)
    F = H-A+A.T
    Q = sp.Matrix(prices)
    R = Q.copy()
    R[i, :] = sp.Matrix([other])
    for M in (Q, R):
        for j in range(n):
            p = M[j, :].T
            assert p[j] == 0 and min(p) >= 0 and sum(p) > 0
            assert (H*p)[j] > 0
            assert all((H*p)[k] <= 0 for k in range(n) if j != k)
            if mode == "rect":
                rectangle(A, p, j)
            else:
                assert all((F*p)[k] <= 0 for k in range(n) if j != k)
    u, v = Q.det(), R.det()
    assert u*v < 0
    # All rows except i agree. Clearing the row denominators
    # never changes the sign of either determinant.
    B = Q.copy()
    B[i, :] = abs(v)*Q[i, :] + abs(u)*R[i, :]
    assert B.det() == 0 and B.rank() == n-1
    c, = B.T.nullspace()
    assert min(c) < 0 < max(c)
    x = B.T*c.applyfunc(lambda a: max(a, 0))
    assert x == B.T*c.applyfunc(lambda a: max(-a, 0))
    assert min(x) >= 0 and sum(x) > 0
    x /= sum(x)
    assert max(H*x) <= 0
    if mode == "rect":
        rectangle(A, x)
    else:
        assert max(F*x) <= 0
    print(mode, "raw determinants", u, v, "max H", max(H*x), "max F", max(F*x))
    if mode == "rect":
        # Normalizing rows does not affect principal determinant signs.
        X, Y = Q*H.T, R*H.T
        assert X.det() < 0 < Y.det()
        assert Y.extract([0, 9], [0, 9]).det() == -1426995
        assert min(X.diagonal()) > 0 and min(Y.diagonal()) > 0
        # The other family pays even with positive full determinant.
        for size in range(2, n):
            for S in combinations(range(n), size):
                if Y.extract(S, S).det() <= 0:
                    print("first nonpositive minor of second family", S,
                          Y.extract(S, S).det())
                    return
        raise AssertionError("missing principal minor")


def tight():
    # Deleting zero in the directed four-cycle leaves a directed path.
    # Rotate the same valid child price around the cycle.
    A = sp.Matrix(4, 4, lambda i, j: int((j-i) % 4 == 1))
    H = sp.eye(4)+3*A-sp.ones(4)
    Q = sp.Matrix(4, 4, lambda i, j: [0, 9, 1, 3][(j-i) % 4])
    for i in range(4):
        rectangle(A, Q[i, :].T, i)
    E = Q*H.T
    assert all(E[i, j] < 0 for i in range(4) for j in range(4) if i != j)
    assert all(E.extract(S, S).det() > 0 for k in range(1, 4)
               for S in combinations(range(4), k))
    assert E.det() == 0 and E.T*sp.ones(4, 1) == sp.zeros(4, 1)
    print("C4: all proper principal minors positive, full determinant zero")


if __name__ == "__main__":
    tight()
    for item in DATA:
        check(*item)
