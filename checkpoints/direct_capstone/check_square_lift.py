'''Exact tests of two proposed shortcuts. Run on Colab with assertions enabled.'''
from fractions import Fraction
from itertools import combinations

import numpy as np


def adjacency(rows):
    return np.array([[(r >> i) & 1 for i in range(len(rows))] for r in rows],
                    dtype=np.int64)


def check_maximal(A):
    T = A @ A
    assert not np.any(np.diag(A))
    assert not np.any(np.diag(T))
    assert not np.any(T * A.T)
    assert np.all(np.eye(len(A), dtype=np.int64) + A + A.T + T > 0)


def check_prime(A):
    for i, j in combinations(range(len(A)), 2):
        S = {i, j}
        while len(S) < len(A):
            extra = {k for k in set(range(len(A))) - S
                     if len({(A[u, k], A[k, u]) for u in S}) > 1}
            assert extra
            S |= extra


def twisted(A):
    gaps = 1 - np.eye(len(A), dtype=np.int64) - A - A.T
    for u, v in zip(*np.where(A)):
        for w in np.flatnonzero(A[v] * gaps[u]):
            for x in np.flatnonzero(A[u] * A[w] * gaps[v]):
                yield (u, v, w, x)


def local():
    A = adjacency([14, 28, 8, 16, 32, 69, 143, 31])
    check_maximal(A)
    check_prime(A)
    assert (1, 4, 5, 2) in set(twisted(A))
    for row in A:
        S = np.flatnonzero(row)
        assert not list(twisted(A[np.ix_(S, S)]))
    # O_7 contains a transitive triangle with the pendant 1 -> 4.
    assert set(np.flatnonzero(A[7])) == set(range(5))
    assert A[0, 1] and A[0, 2] and A[1, 2] and A[1, 4]
    assert not any(A[4, i] or A[i, 4] for i in (0, 2))
    # 0 and 4 are nonadjacent. 4 has no path back to 0 inside O_7.
    B = A[:5, :5]
    assert (B @ B)[4, 0] == 0
    print("Local TC exclusion does not give local maximality or pendant exclusion")


def adjust(A, w, h):
    i, j = np.where(A)
    z = np.eye(len(A), dtype=np.int64)
    charge = 2*A[i]*A[j] - A.T[j]*(1 - A[i] - z[i])
    assert np.all(w > 0)
    return int(np.min(charge @ w + h[i] - h[j]))


def ten():
    A = adjacency([98, 132, 24, 113, 289, 322, 130, 276, 512, 79])
    check_maximal(A)
    check_prime(A)
    assert (3, 6, 7, 4) in set(twisted(A))
    assert adjust(A, np.array([8, 82, 55, 28, 51, 46, 59, 8, 46, 8]),
                  np.array([10, -6, -22, 64, -38, 18, 48, 0, -54, -62])) == 8
    assert A[8, 9] and not np.any(A[8]*A[9])
    print("Prime order 10, margin 8, one-arc dual")


def lift():
    B = adjacency([266, 396, 1800, 272, 96, 1091, 1159, 1804, 528, 1072, 9])
    check_maximal(B)
    size = np.array([28, 16, 16, 4, 52, 4, 22, 4, 25, 4, 37])
    r = (size-1)//3
    assert np.all(size == 3*r+1)
    block = np.repeat(np.arange(len(B)), size)
    A = B[np.ix_(block, block)].copy()
    for k, s in enumerate(size):
        cell = np.flatnonzero(block == k)
        d = (np.arange(s)[None, :] - np.arange(s)[:, None]) % s
        A[np.ix_(cell, cell)] = (d > 0) & (d <= r[k])
    check_maximal(A)
    assert np.all((A @ A.T)[A > 0] > 0)
    h = np.array([18, 26, 60, 0, -8, 27, -9, 56, -3, 80, 37]) + 2*r
    margin = adjust(A, np.ones(len(A), dtype=np.int64), h[block])
    assert margin >= 1

    # Each of the four complete bipartite arc sets gets one unit.
    # Evaluate all four-state inequalities exactly at individual vertices.
    pairs = list(zip([9, 10, 3, 4], [10, 3, 4, 6]))
    assert all(B[i, j] for i, j in pairs)
    for x in range(len(A)):
        I, O = A[:, x], A[x]
        Z = 1-I-O
        Z[x] = 0
        gap = Fraction(0)
        for i, j in pairs:
            left, right = block == i, block == j
            num = (2*I[left].sum()*I[right].sum()
                   - (O[left].sum()+Z[left].sum())*O[right].sum())
            gap += Fraction(int(num), int(size[i]*size[j]))
        assert gap <= 0
    print("Unweighted order", len(A), "margin", margin, "four-link dual")


if __name__ == "__main__":
    local()
    ten()
    lift()
