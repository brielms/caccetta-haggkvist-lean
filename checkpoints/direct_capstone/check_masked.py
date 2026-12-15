'''Run with assertions enabled on Colab. Only integer arithmetic is used.'''
import numpy as np


def adj(rows):
    return np.array([[(r >> j) & 1 for j in range(len(rows))]
                     for r in rows], dtype=np.int64)


def arc_table(A):
    assert not (A*A.T).any() and not ((A@A)*A.T).any()
    i, j = np.where(A)
    I = np.eye(len(A), dtype=np.int64)
    C = 2*A[i]*A[j] - A.T[j]*(1-A[i]-I[i])
    Q = C + A[j] + I[j] - A[i] - I[i]
    F = 2*A + A.T + I - 1
    assert np.array_equal(Q, (A-A.T)[j] + A[i]*F[j])
    return i, j, C, Q


def incompatible():
    # Every local probability exists. Imposing all those inequalities
    # on the outgoing conditional laws destroys global feasibility.
    A = adj([3410, 3412, 2776, 2769, 3392, 4288, 4480, 4864, 5632,
             7168, 6176, 4192, 8192, 15])
    i, j, C, Q = arc_table(A)
    w = [70, 70, 70, 70, 21, 1, 1, 1, 1, 1, 1, 1, 273, 14]
    y = np.zeros_like(A)
    y[0, [6, 8, 10, 11]] = [107, 20, 2, 8]
    y[1, [6, 8, 10, 11]] = [53, 38, 21, 25]
    y[2, [6, 7, 9, 11]] = [141, 55, 37, 44]
    y[3, [6, 7, 9, 11]] = [142, 125, 107, 113]
    y[4, [6, 8]] = [22, 15]
    assert min(w) > 0 and (y >= 0).all() and np.array_equal(y*A, y)
    H = np.eye(len(A), dtype=np.int64) + 3*A - 1
    assert min(Q @ w + (H[j]*y[i]).sum(1)) == 1
    X, Y = [6, 8, 10, 11], [6, 7, 9, 11]
    supports = [X, X, Y, Y, X] + [[12]]*7 + [[13], [0, 1, 2, 3]]
    for u, S in enumerate(supports):
        assert A[u, S].all()
        assert max(H[S].sum(0)[A[u] > 0]) <= 0
    print('Order 14 passes every local test. The joint system fails.')


def four_layers(A):
    # Cross-check all crossing prices on unrestricted 3-free inputs.
    n = len(A)
    I = np.eye(n, dtype=np.int64)
    B = np.kron(np.eye(4, dtype=np.int64), A)
    B += np.kron(adj([2, 4, 8, 1]), 1-I)
    u, v, C, Q = arc_table(B)
    d = A.sum(1)
    assert (B.sum(1) == np.tile(d + n - 1, 4)).all()
    a, b = u % n, v % n
    cross = u//n != v//n
    gap = 1-A[a, b]-A[b, a]
    val = C.sum(1)
    assert np.all(val[cross] == (d[a] + 2*d[b] - n + 2*gap)[cross])
    assert np.all(Q.sum(1)[cross] == (3*d[b] - n + 2*gap)[cross])
    assert np.all(val[~cross] >= d[a[~cross]] - 2)
    size = (B[u]*B[v]).sum(1)
    assert np.all(size[cross] == (d[b]-A[b, a])[cross])
    assert np.all(size[~cross] >= n-2)


if __name__ == '__main__':
    incompatible()
    for rows in ([2, 4, 8, 1], [98, 132, 24, 113, 289, 322, 130, 276, 512, 79],
                 [30, 516, 232, 144, 1026, 2368, 280, 4384, 1, 492, 934, 347, 2419]):
        four_layers(adj(rows))
    print('Verified the matching formulas on three controls.')
