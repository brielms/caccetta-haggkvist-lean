"""Exact examples of gains from simultaneous contractions. Run on Colab."""

from fractions import Fraction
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


def triangle_control():
    rows = [130816, 433921, 290689, 233221, 240449, 30477, 355105, 317201, 261632,
               523264, 116817920, 116477952, 116556800, 116721664, 83006464, 116793344,
               116413440, 133439488, 133695488, 511, 34078974, 72876154, 43516028,
               35127518, 67633279, 17301758, 5243134]
    A = graph(rows)
    assert A * sp.ones(27, 1) == 9 * sp.ones(27, 1)
    assert sp.trace(A**3) == 573
    S = {20, 25}
    T = set(range(1, 8)) | {19}
    assert all(A[i, j] for i in S for j in T)
    assert len(S) + 3 * len(T) < 27 < len(S) + 3 * len(T) + 2
    print("triangle control", len(S) + 3 * len(T), "plus reserve > 27")


def perturbed_controls():
    # Stress the numerical analogue with coefficient c in place of 3.
    # Rotate one member of the source set to 0, then use all parents.
    c = 3 * (1 + Fraction(1, 10000))
    for r in range(2, 9):
        n = 3 * r + 1
        delta = 1 + c * r - n
        out = [{(i + j) % n for j in range(1, r + 1)} for i in range(n)]
        margins = []
        for k in range(1, r + 1):
            for R in combinations(out[0], k):
                S = [i for i in range(n) if set(R) <= out[i]]
                if len(S) >= 2:
                    reserve = delta * (c - 1 + 1 / ((c - 1) * k))
                    margins.append(n - len(S) - c * k - reserve)
        assert min(margins) > 0
        print(n, "minimum reserve excess", min(margins))


if __name__ == "__main__":
    perturbed_controls()
    triangle_control()
    for index in (3, 6):
        check(CASES[index][0])
