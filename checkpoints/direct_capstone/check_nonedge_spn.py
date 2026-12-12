"""Exact separation and an optimal support repair at cutoff three.

Only the Python standard library is used. Indices start at zero.
Each pair in REPAIR contributes 1 at both symmetric entries.
"""
from fractions import Fraction
from itertools import combinations
from math import lcm

ROWS = (254, 508, 8, 16, 32, 68, 140, 284, 572, 125)
WITNESS = (2, 2, -1, -1, -1, -1, 0, 0, 2, 2)
BUDGET = (12, 9, -6, -6, -6, -5, 0, 3, 9, 12)
REPAIR = {(0, 2), (0, 3), (0, 4), (4, 6), (5, 7)}
V = range(len(ROWS))
PAIRS = set(combinations(V, 2))


def edge(i, j):
    return (ROWS[i] >> j) & 1


def path2(i, j):
    return any(edge(i, k) and edge(k, j) for k in V)


def graph_checks():
    for i in V:
        assert not edge(i, i) and not path2(i, i)
        reached = {i}
        for _ in V:
            reached |= {v for u in reached for v in V if edge(u, v)}
        assert reached == set(V)
        for j in V:
            if edge(i, j):
                assert not path2(j, i)
            elif i != j:
                assert edge(j, i) or path2(j, i)
    for size in range(2, len(V)):
        for part in combinations(V, size):
            outside = set(V) - set(part)
            assert any(len({(edge(i, j), edge(j, i)) for j in part}) > 1 for i in outside)


def reduced():
    # At n = 10, the factor q²/(n−1) equals one.
    d = [sum(edge(k, i) for k in V) for i in V]
    return [[9 * sum(edge(k, i) * edge(k, j) for k in V)
             - d[i] * d[j] + int(i != j) for j in V] for i in V]


def value(M, x):
    y = [sum(edge(i, j) * x[j] for j in V) for i in V]
    t = Fraction(3 * sum(y), len(V) - 1)
    phi = sum((t - 3 * z)**2 for z in y) - t*t + sum(x)**2 - sum(z*z for z in x)
    assert phi == sum(x[i] * M[i][j] * x[j] for i in V for j in V)
    return phi, t


def factor(M):
    # Fraction-free elimination. The pivots are the leading principal minors.
    B = [row[:] for row in M]
    columns, pivots, denoms = [], [], []
    prev = 1
    for k in V:
        pivot = B[k][k]
        assert pivot > 0
        cols = [B[i][k] if i >= k else 0 for i in V]
        columns.append(cols)
        pivots.append(pivot)
        denoms.append(prev * pivot)
        for i in range(k+1, len(V)):
            for j in range(k+1, len(V)):
                t = pivot * B[i][j] - cols[i] * cols[j]
                assert t % prev == 0
                B[i][j] = t // prev
        prev = pivot
    D = lcm(*denoms)
    weights = [D // d for d in denoms]
    for i in V:
        for j in V:
            assert D * M[i][j] == sum(w * c[i] * c[j] for w, c in zip(weights, columns))
    return pivots, D, weights, columns


def check():
    graph_checks()
    missing = {(i, j) for i, j in PAIRS if not (edge(i, j) or edge(j, i))}
    arcs = PAIRS - missing
    M = reduced()
    a = WITNESS
    assert all(a[i] * a[j] >= 0 for i, j in missing)
    assert value(M, a) == (-4, -5)

    b = BUDGET
    raw, t = value(M, b)
    cost = sum(2 * min(0, b[i] * b[j]) for i, j in missing)
    best = min(b[i] * b[j] for i, j in arcs)
    assert (raw, cost, best) == (-322, -30, -72)
    assert raw - cost - 4 * best == -4

    assert REPAIR & arcs == {(0, 2), (0, 3), (0, 4)}
    assert all(edge(i, j) and path2(i, j) for i, j in REPAIR & arcs)
    for i, j in REPAIR:
        M[i][j] -= 1
        M[j][i] -= 1
    pivots, den, weights, cols = factor(M)
    print('Prime, strong, maximal and 3-free. Nonedge separation = -4.')
    print('Budget witness: value', raw, 'shift', t, 'two-pair upper bound', raw - cost - 4 * best)
    print('Three arc pairs suffice. Leading principal minors:', pivots)
    return den, weights, cols


if __name__ == '__main__':
    check()
