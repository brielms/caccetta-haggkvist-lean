"""Exact checks for ChargeThree on Colab. Run without -O.

NumPy uses object arrays of Python integers. Sylvester's criterion is
checked by exact Bareiss determinants for both sides of the example.
"""
import numpy as np
from sympy import Matrix


ROWS = (992, 2141, 2289, 2261, 417, 9984, 2976, 8992, 26112, 4096, 21002,
        432, 2078, 22018, 4622)
UPPER = (
    1156, 77, 13, 13, 2129, 780, 63, 746, 458, 1902, 31, 458, 2781, 1353, 13,
    137, 10, 10, 101, 110, 100, 48, 236, 10, 43, 123, 406, 358, 10,
    20, 10, 17, 21, 10, 21, 20, 10, 10, 12, 62, 39, 10,
    20, 17, 21, 10, 21, 20, 10, 10, 12, 62, 39, 10,
    3981, 1426, 82, 1382, 778, 3577, 40, 819, 5084, 2418, 17,
    575, 91, 517, 409, 1237, 46, 356, 2010, 1051, 21,
    90, 42, 188, 10, 35, 98, 329, 286, 10,
    513, 294, 1237, 28, 297, 1826, 881, 21,
    540, 560, 80, 339, 1480, 992, 20,
    3284, 10, 671, 4401, 1986, 10,
    29, 43, 158, 128, 10,
    263, 1278, 744, 12,
    7176, 3769, 62,
    2196, 39,
    20)
OFFSET = (4534, -552, -59, -59, 8855, 3298, -214, 1673, 1433, 9959, -43,
          3439, 11465, 969, -23)
ALPHA = (0, 11, 0, 0, 18, 0, 0, 0, 10, 23, 0, 0, 29, 0, 0)
D = (10, 60, 2, 0, 29, 1, 24, 0, 81, 103, 0, 38, 40, 9, 4)
# Unused capacities in (column, tail, amount) order.
UNUSED = ((1, 5, 1), (1, 8, 81), (1, 9, 50), (2, 8, 79), (2, 9, 1),
          (2, 13, 9), (3, 5, 1), (3, 8, 79), (3, 9, 1), (3, 13, 9),
          (5, 1, 1), (6, 13, 9), (6, 14, 1), (7, 1, 1), (10, 4, 1),
          (10, 6, 9), (10, 11, 2), (13, 2, 2), (13, 6, 19), (14, 4, 1),
          (14, 5, 1), (14, 6, 9), (14, 11, 1))
NONNEG = (
    (0, 2, 3), (0, 3, 2), (0, 10, 4), (0, 14, 3), (1, 2, 5), (1, 3, 5),
    (1, 9, 18), (1, 10, 10), (1, 14, 10), (2, 3, 3), (2, 4, 2), (2, 5, 1),
    (2, 6, 2), (2, 7, 1), (2, 8, 1), (2, 9, 21), (2, 10, 4), (2, 11, 1),
    (2, 14, 4), (3, 4, 3), (3, 8, 2), (3, 9, 21), (3, 10, 4), (3, 14, 3),
    (4, 10, 3), (4, 14, 2), (5, 7, 2), (5, 8, 5), (5, 10, 3), (5, 14, 5),
    (6, 9, 58), (6, 10, 6), (6, 14, 5), (7, 8, 5), (7, 10, 4), (7, 14, 6),
    (8, 9, 4), (8, 10, 1), (8, 14, 1), (9, 10, 6), (9, 13, 4), (9, 14, 8),
    (10, 10, 3), (10, 11, 2), (10, 12, 1), (10, 13, 1), (10, 14, 9),
    (11, 14, 1), (12, 14, 1), (13, 14, 1), (14, 14, 3))


def pd(M):
    assert (M == M.T).all()
    for i in range(1, len(M)+1):
        det = Matrix(M[:i, :i]).det(method="bareiss")
        assert det > 0
    return det


def check_graph(A, I):
    n = len(A)
    assert (A + A.T + I <= 1).all() and not (A @ A @ A).trace()
    assert (A + A.T + A @ A + I > 0).all()
    R = A + I
    for _ in range(n):
        R = R @ (A + I)
    assert R.min() > 0
    for i in range(n):
        for j in range(i+1, n):
            S, todo = {i, j}, [j]
            while todo:
                k = todo.pop()
                for v in range(n):
                    if v not in S and (A[i, v] != A[k, v] or A[v, i] != A[v, k]):
                        S.add(v)
                        todo.append(v)
            assert len(S) == n
    E = 1 - I - A - A.T
    for F, v in ((A-E, (2, 24, 0, 0, 10, 0, 10, 0, 39, 50, 0, 18, 17, 0, 0)),
                 (A.T-E, (20, 0, 69, 51, 0, 63, 40, 45, 81, 0, 57, 7, 53, 39, 75))):
        assert min(v) >= 0 and max(F.T @ np.array(v, dtype=object)) < 0
    return E


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    n = len(ROWS)
    A = np.array([[(r >> j) & 1 for j in range(n)] for r in ROWS], dtype=object)
    I = np.eye(n, dtype=int).astype(object)
    E = check_graph(A, I)
    H = I + 3*A - 1
    X = 0*I
    X[np.triu_indices(n)] = UPPER
    X = X + X.T - np.diag(X.diagonal())
    assert X.min() > 0
    Y = H @ X
    assert Y.trace() == 14 and min(Y.diagonal()) < 0
    price = np.array(OFFSET, dtype=object)[None, :] - Y
    loss = (A*price - E*np.maximum(0, price)).sum(1)
    assert min(loss) == 3
    print("Uniform obstruction, determinant", pd(X), "trace", Y.trace(), "loss", loss)

    # B is indexed by (tail, column), as in Charge.Balance.
    W, M = 0*I, 0*I
    for j, i, t in UNUSED:
        W[i, j] = t
    for i, j, t in NONNEG:
        M[i, j] = M[j, i] = t
    cap = np.diag(np.array(D, dtype=object)) @ E
    Z = cap - W
    assert min(D) >= 0 and min(ALPHA) >= 0 and sum(ALPHA) == 91
    assert W.min() >= 0 and Z.min() >= 0 and M.min() >= 0
    B = np.diag(np.array(D, dtype=object)) @ A - Z
    assert not any(B.sum(0))
    C = (B.T - np.diag(np.array(ALPHA, dtype=object))) @ H - M
    print("Variable certificate, determinant", pd(C+C.T), "budget", sum(D), "/", sum(ALPHA))


if __name__ == "__main__":
    main()
