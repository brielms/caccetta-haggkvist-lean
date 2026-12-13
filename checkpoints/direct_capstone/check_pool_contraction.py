"""Exact examples of gains from simultaneous contractions. Run on Colab."""

from itertools import combinations
from math import gcd, lcm

import sympy as sp

from check_transport_reversal import CASES, check_graph, graph


PAIRS = ((1, 3), (2, 4), (6, 10), (7, 9))


def check(rows):
    A = graph(rows)
    check_graph(A)
    n = len(rows)
    V = set(range(n))
    out = [{j for j in V if A[i, j]} for i in range(n)]
    y = (sp.eye(n) + 3 * A).inv() * sp.ones(n, 1)
    scale = lcm(*(int(z.q) for z in y))
    w = [int(z * scale) for z in y]
    assert gcd(*w) == 1 and min(w) > 0 and scale < sum(w)

    def mass(S):
        return sum(w[i] for i in S)

    def common(S):
        return set.intersection(*(out[i] for i in S))

    assert all(w[i] + 3 * mass(out[i]) == scale for i in V)
    best = max(mass(S) + 3 * mass(common(S)) - scale
               for k in range(2, n) for S in combinations(V, k) if common(S))
    assert best < 0

    def margins(pairs):
        rest = V.difference(*pairs)
        cells = [set(p) for p in pairs] + [{i} for i in sorted(rest)]
        B = sp.Matrix([[int(bool(common(S) & T)) for T in cells] for S in cells])
        assert all(sp.trace(B**k) == 0 for k in (1, 2, 3))
        m = sp.Matrix([mass(S) for S in cells])
        delta = m + 3 * B * m - scale * sp.ones(len(cells), 1)
        assert all(d >= 0 for d in delta[len(pairs):])
        return delta[:len(pairs)]

    for k in range(1, len(PAIRS)):
        for sub in combinations(PAIRS, k):
            assert min(margins(sub)) < 0
    gains = margins(PAIRS)
    assert min(gains) > 0
    print(n, "mass", sum(w), "load", scale, "best individual", best, "joint", gains)


if __name__ == "__main__":
    for index in (3, 6):
        check(CASES[index][0])
