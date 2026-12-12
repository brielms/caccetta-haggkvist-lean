"""Exact checks for the cycle transport criterion. Run in Colab with NetworkX and SymPy."""

from collections import defaultdict
from fractions import Fraction as F
from math import isqrt, lcm

import networkx as nx
import sympy as sp


def tight(q, r):
    """Two variable steps add to r+1 and the other q-1 steps have length r."""
    n = q * r + 1
    arcs = {(i, (i + s) % n) for i in range(n) for s in range(1, r + 1)}
    used = set()
    for t in range(1, q - 1):
        rights = set()
        band = set()
        for i, j in arcs:
            s = (j - i) % n
            k = (j + t * r) % n
            z = (k + r + 1 - s) % n
            assert (z + (q - 1 - t) * r) % n == i
            rights.add((k, z))
            for a, b in ((i, k), (j, z)):
                assert t * r < (b - a) % n <= (t + 1) * r
                band.add((a, b))
        assert rights == arcs and len(band) == n * r and used.isdisjoint(band)
        used |= band
    gaps = {(a, b) for a in range(n) for b in range(n)
            if a != b and (a, b) not in arcs and (b, a) not in arcs}
    assert used == gaps


def min_error(c, links, *, allocations=False):
    """Minimize the two marginal errors over nonnegative edge amounts.

    Split at an exact integral minimum cut whenever the two margins
    cannot be filled in proportion. The final inequalities check global
    optimality independently of the recursion.
    """
    flow = {}

    def solve(left, right):
        if not left or not right:
            return
        u, v = sum(c[i] for i in left), sum(c[j] for j in right)
        graph = nx.DiGraph()
        for i in left:
            graph.add_edge("source", (0, i), capacity=v * c[i])
            for j in links[i] & right:
                graph.add_edge((0, i), (1, j), capacity=u * v + 1)
        for j in right:
            graph.add_edge((1, j), "sink", capacity=u * c[j])
        value, rows = nx.maximum_flow(graph, "source", "sink")
        if value == u * v:
            for i in left:
                for (_, j), z in rows[0, i].items():
                    if z:
                        flow[i, j] = F(2 * z, u + v)
            return
        _, (cut, _) = nx.minimum_cut(graph, "source", "sink")
        a = {i for i in left if (0, i) in cut}
        b = {j for j in right if (1, j) in cut}
        assert a and b != right
        solve(a, b)
        solve(left - a, right - b)

    solve(set(c), set(c))
    x, y = defaultdict(F), defaultdict(F)
    for (i, j), mass in flow.items():
        assert j in links[i] and mass > 0
        x[i] += mass
        y[j] += mass
    for i in c:
        for j in links[i]:
            # Half the derivative at the computed flow.
            slope = x[i] / c[i] + y[j] / c[j] - 2
            assert slope >= 0 and (slope == 0 or (i, j) not in flow)
    # With symmetric links the two optimal margin vectors coincide.
    assert all(x[i] == y[i] for i in c)
    if allocations:
        return flow, x, y
    return sum((c[i] - x[i]) ** 2 / c[i] for i in c)


def affinity(c, links):
    """Enclose the optimal two-sided loss using only rational arithmetic."""
    flow, x, y = min_error(c, links, allocations=True)
    precision = 10**15
    above = below = 2 * sum(c.values())
    left, right = defaultdict(F), defaultdict(F)
    for (i, j), v in flow.items():
        a, b = c[i] * v / x[i], c[j] * v / y[j]
        left[i] += a
        right[j] += b
        t = a * b * precision**2
        k = isqrt(t.numerator // t.denominator)
        assert k**2 <= t < (k + 1)**2
        above -= 2 * F(k, precision)
        below -= 2 * F(k + 1, precision)
    for i in c:
        # Squared reciprocal prices h_i^2 = x_i / (2c_i - x_i).
        # Equality on used pairs makes the upper and lower bounds coincide
        # before rounding the square roots.
        assert left[i] <= c[i] and right[i] <= c[i]
        assert 0 <= x[i] < 2 * c[i]
        assert left[i] == c[i] or x[i] == 0
        assert right[i] == c[i] or y[i] == 0
        for j in links[i]:
            product = x[i] * y[j] / ((2 * c[i] - x[i]) * (2 * c[j] - y[j]))
            assert product >= 1
            if (i, j) in flow:
                assert product == 1
                assert x[i] / (2 * c[i] - x[i]) == (x[i] / c[i]) / (y[j] / c[j])
    return below, above


def square(rows, triangle=False, *, expect_separate=True, expect_sum=True):
    n = len(rows)
    arcs = {(i, j) for i in range(n) for j in range(n) if rows[i] >> j & 1}
    assert not any((j, i) in arcs for i, j in arcs)
    has_triangle = any((j, k) in arcs and (k, i) in arcs
                       for i, j in arcs for k in range(n))
    assert has_triangle == triangle
    links = {(i, j): {(k, z) for k, z in arcs
                      if (j, k) in arcs and (z, i) in arcs} for i, j in arcs}
    unit = min_error({e: 1 for e in arcs}, links)
    print("Order", n, "unit error", unit, "arc excess", 3 * len(arcs) - n * (n - 1))
    if triangle:
        assert unit == 0 and 3 * len(arcs) > n * (n - 1)
        return
    assert 3 * len(arcs) - n * (n - 1) <= unit
    mat = sp.eye(n)
    for i, j in arcs:
        mat[i, j] = 3
    inv = mat.inv()
    one = sp.ones(n, 1)
    w, p = inv * one, inv.T * one
    assert min(w) > 0 and min(p) > 0 and sum(w) == sum(p)
    scale = lcm(*(int(t.q) for t in [*p, *w]))
    w = [int(t * scale) for t in w]
    p = [int(t * scale) for t in p]
    total = sum(w)
    assert all(w[i] + 3 * sum(w[b] for a, b in arcs if a == i) == scale for i in range(n))
    assert all(p[j] + 3 * sum(p[a] for a, b in arcs if b == j) == scale for j in range(n))
    exact = min_error({(i, j): p[i] * w[j] for i, j in arcs}, links) / total ** 2
    mu = F(scale, total) - 1
    separation = F(sum((x - y) ** 2 for x, y in zip(p, w)), 6 * total ** 2)
    assert exact >= mu + separation
    print("Normalized slack", mu, "separation / 6", separation, "optimal error", exact)
    print("Difference from separation alone", float(exact - separation))
    lo, hi = affinity({(i, j): p[i] * w[j] for i, j in arcs}, links)
    a, b = (x / total**2 - 2 * separation for x in (lo, hi))
    assert (b < 0) if expect_separate else (a > 0)
    z, d = [x + y for x, y in zip(p, w)], [x - y for x, y in zip(p, w)]

    def value(v):
        return sum(t*t for t in v) + 3 * sum(v[i]*v[j] for i, j in arcs) - sum(v)**2

    assert value(z) + value(d) == 4 * total**2 * mu
    lo, hi = affinity({(i, j): z[i] * z[j] for i, j in arcs}, links)
    if expect_sum:
        assert hi + 2 * value(d) < 0
    else:
        assert lo + 2 * value(d) > 0
    assert hi >= 2 * value(z)
    print("Two-sided excess against the target, separate and averaged prices",
          float(b), float((hi + 2 * value(d)) / (4 * total**2)))


def return_spread():
    """A threefold blowup of C9(1,2,3) meets the new spread threshold."""
    n, r = 27, 9
    rows = [{j for j in range(n) if (j // 3 - i // 3) % 9 in (1, 2, 3)}
            for i in range(n)]
    assert all(len(s) == r for s in rows)
    loads = [sum(i in rows[l] for k in rows[j] for l in rows[k])
             for i in range(n) for j in rows[i]]
    assert min(loads) == 27 and max(loads) == 63
    # Use a rational lower bound on the square root of the load ratio.
    s = F(13, 20)
    assert s*s*max(loads) <= min(loads)
    assert r * (1 - s)**2 < 1 + s*s
    # Scaling by the midpoint alone allows too much squared error.
    assert r * F(max(loads) - min(loads), max(loads) + min(loads))**2 > 1
    assert any(i in rows[k] for i in range(n) for j in rows[i] for k in rows[j])
    print("Return spread passed", min(loads), max(loads))


if __name__ == "__main__":
    return_spread()
    for cutoff in range(3, 11):
        for degree in range(1, 10):
            tight(cutoff, degree)
    print("Tight circulants passed")
    square([992, 2141, 2289, 2261, 417, 9984, 2976, 8992, 26112, 29696, 20490, 432, 2078, 21506, 4110])
    square([1542, 524, 56, 112, 224, 448, 523649, 523523, 523779, 28, 461318, 94726, 8711, 16903, 33287, 266759, 193030, 324102, 14854])
    square([2627594, 6164, 58816, 6162, 1220, 4130827, 58272, 4186913, 4162089, 4128811, 58304, 5140, 1108, 4129577, 4137513, 4145705, 530443, 71691, 727050, 1054730, 2234378, 268298],
           expect_separate=False)
    square([6, 416, 66, 129, 69, 24, 10, 272, 48], expect_sum=False)
    square([130816, 433921, 290689, 233221, 240449, 30477, 355105, 317201, 261632,
               523264, 116817920, 116477952, 116556800, 116721664, 83006464, 116793344,
               116413440, 133439488, 133695488, 511, 34078974, 72876154, 43516028,
               35127518, 67633279, 17301758, 5243134], triangle=True)
