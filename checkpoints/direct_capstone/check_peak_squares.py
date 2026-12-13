"""Integer checks for PeakSquares on the irregular 15-vertex control.
Run on Colab using NumPy and SymPy, without -O.
"""
import numpy as np
from sympy import Matrix

ROWS = (992, 2141, 2289, 2261, 417, 9984, 2976, 8992, 26112, 29696,
        20490, 432, 2078, 21506, 4110)
BASE = (1, 3, 4, 4, 1, 4, 1, 4, 4, 0, 4, 1, 1, 4, 4)
D = (1090, 3054, 2422, 3054, 553, 2916, 1177, 3054, 1485, 1612, 2985,
     771, 1031, 3054, 1997)
W_ENTRIES = ((0, 12, 755), (4, 6, 493), (5, 12, 69), (9, 11, 132),
             (12, 0, 74), (14, 0, 254), (14, 6, 171))
N_ENTRIES = ((1, 12, 1529), (4, 11, 676), (6, 9, 808), (8, 11, 187),
             (9, 6, 804), (11, 4, 676), (11, 8, 187), (12, 1, 1525))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    n = len(ROWS)
    A = np.array([[(r >> j) & 1 for j in range(n)] for r in ROWS], dtype=object)
    I = np.eye(n, dtype=int).astype(object)
    assert (A+A.T+I <= 1).all() and not (A@A@A).trace()
    assert (A+A.T+A@A+I > 0).all()
    H = I + 3*A - 1
    F = H - A + A.T
    p = np.array(BASE, dtype=object)
    d = np.array(D, dtype=object)
    W, N = 0*I, 0*I
    for i, j, k in W_ENTRIES:
        W[i, j] = k
    for i, j, k in N_ENTRIES:
        N[i, j] = k
    R = -np.outer(H@p, I[0])
    assert min(d) >= 1 and min(W.min(), N.min(), R.min()) >= 0
    E = 1 - I - A - A.T
    assert (W <= E @ np.diag(d)).all()
    assert not any(F.T@d + W.sum(axis=1))
    # a = 1, b = z = 0, M = 0. Check all signed x,t.
    L = H + R
    Q = H.T @ np.diag(d) @ F + W @ H - F.T @ N @ F - L.T @ L
    K = Q + Q.T
    assert p[0] == 1 and not any(K@p)
    minors = [Matrix(K[1:i, 1:i]).det(method="bareiss") for i in range(2, n+1)]
    assert min(minors) > 0
    print("All 14 leading minors positive, final determinant", minors[-1])
    # An exact obstruction to any strictly positive diagonal multiplier
    # on the unshifted cone, via a one-sided derivative at p.
    v = np.array([71, 32, 154, 46, 135, 118, 19, 10, 226, 160, 82, 89,
                  198, -14, 190], dtype=object)
    assert min(p) >= 0 and max(F@p) <= 0 and not any((H@p)*(F@p))
    assert min(100*p+v) >= 0 and max(F@(100*p+v)) <= 0
    der = (H@v)*(F@p) + (H@p)*(F@v)
    assert max(der) == 0 and min(der) < 0
    print("Unshifted derivatives", der.tolist())
    # A strictly negative upper bound proportional to the total deficit
    # cannot be forced by a finite positive multiplier on the cap.
    y = np.array([0, 3, 0, 0, 20, 0, 6, 0, 0, 30, 0, 4, 27, 0, 0], dtype=object)
    assert min(y+100*p) >= 0 and max(H@(y+100*p)) <= 18
    assert max(F@(y+100*p)) <= 0 and sum(F@p) < 0
    assert not any((H@p)*(F@y) + (H@y-18)*(F@p))
    print("Capped product constant along the ray, total deficit unbounded")


if __name__ == "__main__":
    main()
