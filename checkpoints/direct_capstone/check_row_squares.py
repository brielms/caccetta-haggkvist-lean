"""Exact controls for RowSquares. Run on Colab with NumPy and no -O."""
import numpy as np


N = 62
STEPS = (1, 4, 7, 8, 11, 18, 21, 24, 25, 28, 32, 35, 39, 42, 45, 49, 52, 56, 59)
Y = (162, 51, 141, 0, 147, 4, 83, 9, 162, 154, 42, 3, 145, 67, 162, 82,
     162, 4, 162, 13, 155, 121, 137, 0, 162, 102, 140, 147, 25, 27, 0, 161,
     49, 124, 162, 140, 0, 76, 0, 162, 143, 128, 10, 148, 74, 153, 91, 162,
     162, 162, 24, 122, 110, 148, 13, 0, 111, 157, 122, 20, 36, 0)
INTERIOR = (1112, 337, 912, 20, 994, 20, 542, 67, 1112, 1033, 273, 51, 1002,
            438, 1112, 576, 1112, 20, 1027, 110, 1112, 790, 973, 20, 1112,
            741, 1007, 1071, 136, 235, 52, 1105, 359, 888, 1112, 1068, 20,
            568, 20, 1112, 1021, 881, 102, 1004, 495, 1075, 592, 1112, 1112,
            1091, 129, 804, 744, 966, 40, 20, 749, 1027, 756, 125, 252, 20)
DISTANCE = (0, 0, 0, 1319, 1407, 0, 0, 0, 4596, 0, 0, 0, 142, 0, 248, 0,
            0, 623, 0, 142, 0, 1250, 0, 4596, 0, 0, 0, 565, 0, 0, 0, 1125)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    v = np.arange(N)
    diff = (v[None, :] - v[:, None]) % N
    # Object arrays use Python integers even for the matrix products.
    A = np.isin(diff, STEPS).astype(int).astype(object)
    I = np.eye(N, dtype=int).astype(object)
    assert (A + A.T + I <= 1).all() and not (A @ A @ A).trace()
    assert (A + A.T + A @ A + I > 0).all()
    H = I + 3*A - 1
    F = H - A + A.T
    M = np.vstack([H, F])
    for i in range(N):
        y = np.roll(np.array(Y, dtype=object), i)
        assert min(y) >= 0 and max(y) <= 165
        assert max(M @ y) == H[i] @ y == 4
        assert max(M @ (165-y)) == F[i] @ (165-y) == 2
        p = np.roll(np.array(INTERIOR, dtype=object), i)
        q = 1132 - p
        assert min(p) > 0 and min(q) > 0
        assert H[i] @ p == F[i] @ q == 0
        assert max(np.delete(M @ p, i)) < 0
        assert max(np.delete(M @ q, N+i)) < 0
        assert (H[i, (i+1) % N], H[i, (i-1) % N]) == (2, -1)
        assert (F[i, (i+1) % N], F[i, (i-1) % N]) == (1, 0)
    print("Both splits verified at every vertex")

    # Stack x,t,t-Hx,t-Fx by applying P to the vector (x,t).
    P = np.zeros((3*N+1, N+1), dtype=object)
    P[:N, :N], P[N:, -1], P[N+1:, :N] = I, 1, -M
    X = np.full((N+1, N+1), 12167, dtype=object)
    X[-1, -1] = 53894
    X[:N, :N] = np.array(DISTANCE, dtype=object)[np.minimum(diff, N-diff)]
    Z = P @ X @ P.T
    assert (Z == Z.T).all() and Z.min() >= 0
    assert Z[N, N] > 0 and not any(Z[N+1:2*N+1, 2*N+1:].diagonal())
    assert Z[0, 0]*Z[N, N] < Z[0, N]**2
    print("Entrywise nonnegative moment matrix with negative principal minor")

    # The quadratic certificate is proved for all abelian Cayley graphs.
    assert (H @ H.T == H.T @ H).all()
    assert (H.sum(0) == H.sum(1)).all() and (F.sum(0) == -4).all()
    print("Forward and reverse squared deficits agree")


if __name__ == "__main__":
    main()
