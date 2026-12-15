'''Integer checks of the nonstationary transit examples. Run on Colab.'''
import numpy as np


BASE = [30, 516, 232, 144, 1026, 2368, 280, 4384, 1, 492, 934, 347, 2419]
TEN = [98, 132, 24, 113, 289, 322, 130, 276, 512, 79]
STEPS = [(1, 2), (2, 4), (4, 8), (8, 9)]


def adj(rows):
    return np.array([[(r >> j) & 1 for j in range(len(rows))]
                     for r in rows], dtype=np.int64)


def charges(A):
    assert not A.diagonal().any() and not (A * A.T).any()
    assert not ((A @ A) * A.T).any()
    i, j = np.where(A)
    C = 2*A[i]*A[j] - A.T[j]*(1 - A[i] - np.eye(len(A), dtype=np.int64)[i])
    return i, j, C


def transit(A, steps, w, h, expected):
    i, j, C = charges(A)
    T = C + 2*A[i] + A[j] + np.eye(len(A), dtype=np.int64)[j] - 1
    row = dict(zip(zip(i, j), T))
    assert list(sum(row[p] for p in steps)) == expected and max(expected) <= 0
    # On a stationary law the potential cancels, ruling out transit payment.
    assert min(w) >= 0 and min(T @ w + np.array(h)[i] - np.array(h)[j]) == 1


def example():
    transit(adj([2, 20, 8, 17, 32, 5]), [(0, 1), (2, 3), (4, 5)],
            [2, 0]*3, [3, 0]*3, [-1, 0]*3)
    H = adj(TEN)
    transit(H, STEPS, [14, 24, 24, 1, 19, 4, 0, 0, 9, 0],
            [72, 80, 76, 96, 66, 76, 98, 20, 33, 0],
            [0, -3, 0, 0, 0, -1, -3, -4, 0, -1])
    s = np.array([7, 6, 9, 0, 0, 0, 0, 0, 5, 0])
    assert s.sum() == 27 and max(s + 3*s @ H) <= 27

    # All blocks except 8 are directed squares. Within 8 use the four
    # different entrance/exit pairs. Every listed walk has unit mass.
    B = adj(BASE)
    square = adj([2, 4, 8, 1])
    blocks = [H if j == 8 else square for j in range(13)]
    label = np.repeat(np.arange(13), list(map(len, blocks)))
    ids = [np.flatnonzero(label == j) for j in range(13)]
    A = B[label][:, label].copy()
    for p, block in zip(ids, blocks):
        A[np.ix_(p, p)] = block
    u, v, C = charges(A)
    assert len(A) == 58 and len(u) == 1052 and min(C.max(axis=1)) == 2
    row = dict(zip(zip(u, v), C))
    paths = []
    for k, (a, b) in enumerate(STEPS):
        paths.append([ids[j][k] for j in (3, 4, 1, 2, 5)])
        paths.append([ids[3][k], ids[7][k], ids[8][a], ids[8][b], ids[0][k]])
    score = sum(row[e] for path in paths for e in zip(path, path[1:]))
    assert max(score) <= 0 and min(score) < 0

    # Global obstruction to equal head and tail marginals.
    w = np.repeat([270, 1639, 1490, 1341, 1788, 0, 0, 596, 0, 0, 0, 0, 0],
                  list(map(len, blocks)))
    h = np.repeat([0, 14546, 13056, 16334, 16036, 9964, 13652, 8772, 0,
                   10076, 7692, 11380, 11380], list(map(len, blocks)))
    w[ids[8]] = [0, 2016, 1344, 672, 1176, 1008, 1680, 0, 1092, 0]
    h[ids[8]] = [8812, 8476, 8140, 10156, 7804, 8980, 9820, 8812, 7468, 7132]
    assert min(w) >= 0 and min(C @ w + h[u] - h[v]) == 112

    # This graph fails the unit-column hypothesis at vertex zero.
    y = np.array([-1]*4 + [2, -1, 3, -1] + [0]*4 + [-1, -1, -1, 0] +
                 [-1, -1, -1, 1, -1, -1, -1, 4, 5, -1, -1, -1, 0, -1, -1, -1] +
                 [-1, -1, -1, 0, 8, 0, 1, -1, -1, -1] + [-1]*16)
    assert y[0] < 0 and min(C @ y) >= 0
    print('Verified both internal separations and all 1052 arcs of the expansion.')
    print('Eight walks pay, stationarity fails, unit column 0 is impossible.')


if __name__ == '__main__':
    example()
