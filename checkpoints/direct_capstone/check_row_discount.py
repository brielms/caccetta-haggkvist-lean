"""One exact RowDiscount certificate per graph. Run on Colab without -O
alongside check_row_split.py. Only integer identities decide acceptance.
"""
from fractions import Fraction

import numpy as np
import scipy.sparse as sp

from check_row_split import PRIME15, PRIME17, SKEW30, certify


BANKS = (130816, 433921, 290689, 233221, 240449, 30477, 355105, 317201, 261632,
         523264, 116817920, 116477952, 116556800, 116721664, 83006464, 116793344,
         116413440, 133439488, 133695488, 511, 34078974, 72876154, 43516028,
         35127518, 67633279, 17301758, 5243134)


HYBRID = (4082, 4084, 36856, 4081, 65312, 65344, 65408, 65296, 1044992,
          1045504, 1046528, 1044736, 16719872, 16728064, 16744448, 10424320,
          267517952, 267649024, 267911168, 267452416, 253755403, 255852559,
          260046863, 252706827, 33554687, 67109119, 134217983, 16777471)


def equations(A):
    n = len(A)
    I = np.eye(n, dtype=int)
    H = 3*A + I - 1
    F = H - A + A.T
    M = np.vstack([H, F])
    one = np.ones((1, n), dtype=int)
    P = sp.eye(n*n, dtype=int)
    C = sp.csr_matrix(np.repeat(I, n, axis=0))
    D = sp.kron(I, M.T)
    total = sp.kron(I, np.ones((1, 2*n), dtype=int))
    columns = sp.kron(one, I)
    # Columns in order are w, R, L, U, V, s, all nonnegative.
    # B = diag(w) H - R M + U = diag(w) F - L M + V.
    # Column totals of B equal -s. Both costs have equal row sums.
    # Normalize the total saving to one before clearing denominators.
    E = sp.bmat([
        [C.multiply((H-F).reshape(-1, 1)), -D, D, P, -P, None],
        [H.T, -columns @ D, None, columns, None, I],
        [None, total, -total, None, None, None],
        [one, -sp.csr_matrix(one) @ total, None, None, None, None]
    ], format="csc")
    assert np.issubdtype(E.dtype, np.integer)
    return E, np.r_[np.zeros(n*n+2*n, dtype=int), 1]


def tight(r):
    """Return adjacency, probability, both charge matrices and saving."""
    n = 3*r + 1
    I = np.eye(n, dtype=object)
    u = np.full(n, Fraction(1, n), dtype=object)
    if not r:
        return 0*I, u, 0*I, 0*I, Fraction(1)
    A = sum(np.roll(I, j, axis=1) for j in range(1, r+1))
    P = np.roll(I, r, axis=1)
    R = Fraction(1, 2)*I + Fraction(1, 4)*P
    L = Fraction(1, 4)*(P @ P) + Fraction(1, 2*n)*np.ones_like(I)
    return A, u, R, L, Fraction(1, 4)


def compose(r, cells):
    A, u, R, L, delta = tight(r)
    assert len(A) == len(cells)
    alpha = min(C[-1] for C in cells)
    n = sum(len(C[0]) for C in cells)
    J = np.zeros((n, len(A)), dtype=object)
    Q = np.zeros((len(A), n), dtype=object)
    inner, left, right = (np.zeros((n, n), dtype=object) for _ in range(3))
    k = 0
    for i, (B, v, X, Y, saving) in enumerate(cells):
        h = slice(k, k+len(B))
        k += len(B)
        J[h, i], Q[i, h], inner[h, h] = 1, v, B
        z = alpha / saving
        left[h, h] = (1-z)*np.eye(len(B), dtype=object) + z*X
        right[h, h] = (1-z)*np.eye(len(B), dtype=object) + z*Y
    return (inner + J @ A @ J.T, u @ Q, left + alpha*(J @ R @ Q),
            right + alpha*(J @ L @ Q), delta*alpha)


def verify_tree(data):
    A, u, R, L, delta = data
    H = 3*A + np.eye(len(A), dtype=object) - 1
    F = H - A + A.T
    assert sum(u) == 1 and min(u) > 0 and delta > 0
    assert not any(u @ F) and not any(u @ H)
    for C in (R, L):
        assert C.min() >= 0 and all(C.sum(axis=1) == 1-delta)
        assert all(u @ C == (1-delta)*u)
    assert np.array_equal(H - R @ H, F - L @ F)
    print(len(A), "nested certificate, saving", delta, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    X = compose(2, [tight(r) for r in (0, 1, 0, 2, 0, 1, 3)])
    verify_tree(X)
    verify_tree(compose(1, [tight(0), X, tight(2), tight(1)]))
    for rows in (PRIME15, PRIME17, SKEW30, BANKS, HYBRID):
        n = len(rows)
        A = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)
        assert not A.trace() and not (A @ A).trace()
        if rows == PRIME15:
            # Zero caps admit a positive, unbalanced solution on a deletion.
            C = np.delete(np.delete(A, 9, axis=0), 9, axis=1)
            H = 3*C + np.eye(n-1, dtype=int) - 1
            F = H - C + C.T
            p = np.array([1, 3, 4, 4, 1, 4, 1, 4, 4, 4, 1, 1, 4, 4])
            assert np.all(np.maximum(H @ p, F @ p) == 0)
            assert np.any(H @ p != F @ p)
            print(n-1, "certified, support", certify(*equations(C), n-1), flush=True)
        if rows == BANKS:
            assert (A @ A @ A).trace() > 0 and all(A.sum(axis=1) == 9)
        else:
            assert not (A @ A @ A).trace()
        print(n, "certified, support", certify(*equations(A), n), flush=True)


if __name__ == "__main__":
    main()
