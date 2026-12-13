"""Exact intersection tests for CH and weighted Seymour on Colab."""

from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
import sympy as sp

from check_skew_three import CONTROLS, ENDPOINTS, graph, pencil


def candidate(A):
    H, K = pencil(A)
    F = H - K
    n = A.rows
    M = H.col_join(F)
    # Maximize the minimum coordinate. The proof checks the rational vector.
    r = linprog(np.r_[np.zeros(n), -1.],
                A_ub=np.c_[np.r_[np.array(M, dtype=float), -np.eye(n)],
                           np.r_[np.zeros(2 * n), np.ones(n)]],
                b_ub=np.zeros(3 * n), A_eq=np.r_[np.ones(n), 0][None, :],
                b_eq=[1])
    assert r.success
    for den in [10000, 1000000, 10**8]:
        v = sp.Matrix([sp.Rational(Fraction(float(x)).limit_denominator(den)) for x in r.x[:n]])
        if sum(v) > 0 and min(v) >= 0 and max(M*v) <= 0:
            return v/sum(v)
    raise AssertionError('No exact rational certificate')


def check_prime():
    A = graph([101728766, 34603516, 992, 33554740, 2020, 12224, 14208, 16842496, 16838144, 16907264, 17037312, 19918848, 991240, 491520, 22196224, 16711680, 79167499, 79495182, 79233055, 112197663, 33554556, 34603103, 45092990, 36700287, 16756736, 10228, 38797822])
    n = A.rows
    assert all(sp.trace(A**k) == 0 for k in (1, 2, 3))
    assert min(sp.eye(n) + A + A.T + A**2) > 0
    assert min((sp.eye(n) + A)**(n-1)) > 0
    for i in range(n):
        for j in range(i):
            block = {i, j}
            todo = [j]
            while todo:
                a = todo.pop()
                for b in set(range(n)) - block:
                    if A[i, b] != A[a, b] or A[b, i] != A[b, a]:
                        block.add(b)
                        todo.append(b)
            assert len(block) == n

    def exact(B, value, prices, dual):
        H, K = pencil(B)
        C = H.col_join(H-K)
        x = sp.Matrix(prices)
        y = sp.Matrix([dual.get(i, 0) for i in range(2*n)])
        assert min(x) >= 0 and min(y) >= 0 and sum(x) > 0 and sum(y) > 0
        assert max(C*x) / sum(x) == value == min(C.T*y) / sum(y)

    exact(A, -sp.Rational(1, 25),
          [138, 0, 0, 0, 0, 30, 0, 24, 0, 45, 19, 60, 0, 0, 44, 0, 0, 38, 90, 0, 0, 0, 64, 0, 0, 24, 24],
          {0: 3, 15: 1, 24: 3, 32: 3, 34: 6, 43: 3, 50: 3, 51: 3})
    exact(A.T, -sp.Rational(2, 2687),
          [0, 0, 498, 1644, 166, 0, 620, 0, 1956, 265, 67, 0, 432, 672, 16, 1812, 996, 0, 0, 0, 1272, 332, 0, 0, 0, 0, 0],
          {3: 501, 5: 28, 8: 594, 13: 411, 15: 396, 16: 189, 20: 780,
           32: 738, 36: 609, 43: 318, 45: 411, 52: 399})
    print("Order-27 prime joint optima -1/25 and -2/2687")


def main():
    check_prime()
    graphs = list(map(graph, CONTROLS + ENDPOINTS))
    graphs.append(sp.Matrix(20, 20, lambda i, j: int((j-i) % 20 in (3,5,7,9,16,18))))
    count = 0
    for A in graphs:
        for B in (A, A.T):
            x = candidate(B)
            H, K = pencil(B)
            assert min(x) >= 0 and sum(x) == 1
            assert max(H*x) <= 0 and max((H-K)*x) <= 0
            count += 1
    print(count, "exact joint certificates")
    # Every principal restriction of the order-eight endpoint graph.
    A = graph(ENDPOINTS[1])
    assert A.rows == 8
    for mask in range(1, 1 << A.rows):
        S = [i for i in range(A.rows) if mask >> i & 1]
        B = A.extract(S, S)
        candidate(B)
        candidate(B.T)
    print("Every nonempty restriction of the order-eight example passes in both directions")
    for rows in ENDPOINTS:
        H, K = pencil(graph(rows))
        F = H - K
        u, = F.nullspace()
        u = u / sum(u)
        assert min(u) == 0 and max(H*u) <= 0
        print("right null certificate", len(rows), "support", sum(a != 0 for a in u))


if __name__ == "__main__":
    main()
