"""Find signed hinge certificates with SciPy and check them with integers.

Only the search uses floating point. Index i+n is the upper copy of i.
Run on Colab with NumPy and SciPy.
"""
from collections import Counter
from fractions import Fraction
from math import lcm
from itertools import combinations

import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse.csgraph import connected_components

G13 = [6386,6388,6392,7409,4128,4160,7296,7184,6399,2359,2560,16,1024]
G26 = [41934878, 50323516, 50323576, 50323696, 50323936, 67101632, 67102592, 41938688, 16774656, 16776193, 16775171, 50327559, 33546255, 8503296, 8617984, 8847360, 917504, 1835008, 3670016, 7340032, 6299648, 12607488, 57344, 16973824, 39780481, 8380672]
G17 = [98182, 98188, 130968, 130992, 131040, 131009, 16259, 768, 17920, 19456, 88064, 12288, 8320, 384, 38912, 14528, 63616]
G21 = [917490, 131060, 131064, 1703921, 480, 263104, 264064, 3840, 7680, 15360, 30720, 61440, 122880, 114704, 98352, 65648, 240, 1703838, 671616, 130962, 655347]

def graph(rows):
    a = np.array([[r >> j & 1 for j in range(len(rows))] for r in rows], dtype=int)
    assert not (np.diag(a).any() or (a * a.T).any() or ((a @ a) * a.T).any())
    return a


def pair(a):
    e = 1 - np.eye(len(a), dtype=int) - a - a.T
    return np.block([[-4 * e, 3 * a.T - e], [3 * a - e, -e]])


def covers(m, free, omit, vector):
    # Object arithmetic for unbounded Python integers.
    d = np.array(vector, dtype=object)
    assert len(d) == len(m) and all(type(u) is int for u in d)
    return (sum(d) > 0 and
            all(i in free or u >= 0 for i, u in enumerate(d)) and
            all(i in omit or u <= 0 for i, u in enumerate(m @ d)))


def pivot():
    a = graph(G13)
    m = pair(a)
    # Every missing nonloop arc already has a short return.
    assert (a + np.eye(len(a)) + a.T + (a @ a).T > 0).all()
    z = [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 5, 3, 7, 0, 0, 0, 4, 0, 0, 2, 0, 4, 11, 12, 0, 0]
    assert min(z) >= 0 and min(m @ z) == 1
    p = [0, 0, 0, 66, 0, 0, 44, -73, 47, 57, 48, 0, 0, 0, 0, 0, 0, 36, 88, 0, 0, 0, 0, 64, 144, 104]
    q = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 1]
    assert covers(m, {7}, set(), p) and covers(m, {20}, set(), q)
    print("G13 signed pivot at 7. Sums", sum(p), sum(q))


def leaf(m, free, omit):
    n = len(m)
    keep = [j for j in range(n) if j not in omit]
    rhs = np.zeros(len(keep))
    signs = [(None, None) if i in free else (0, None) for i in range(n)]
    lp = linprog(np.zeros(n), m[keep], rhs, np.ones((1, n)), [1], bounds=signs)
    if lp.success:
        a = [Fraction(float(u)).limit_denominator(10**6) for u in lp.x]
        den = lcm(*(v.denominator for v in a))
        d = [int(v * den) for v in a]
        if covers(m, free, omit, d):
            return d
    # If rounding fails we can look for a feasible point directly over Z.
    lb = [-np.inf if i in free else 0. for i in range(n)]
    ip = milp(np.zeros(n), integrality=1, bounds=Bounds(lb, np.inf),
              constraints=[LinearConstraint(m[keep], -np.inf, rhs),
                           LinearConstraint(np.ones(n), 1, np.inf)],
              options=dict(time_limit=5.))
    if ip.x is None:
        raise RuntimeError((free, omit, lp.message, ip.message))
    return [int(round(v)) for v in ip.x]


def solve(m, free=frozenset(), omit=frozenset()):
    # Free coordinates are occupied, so the corresponding equations are tight.
    # Omitted ones are zero. Relax all remaining complementarity equations.
    n = len(m) // 2
    pos = sorted(free)
    a = linprog(np.ones(2*n), -m, -np.ones(2*n),
                m[pos] if pos else None, np.ones(len(pos)) if pos else None,
                bounds=[(0, 0) if j in omit else (0, None) for j in range(2*n)])
    if not a.success:
        return leaf(m, free, omit)
    scores = a.x * (m @ a.x - 1)
    j = max(set(range(2*n)) - free - omit, key=scores.__getitem__, default=None)
    if j is None or scores[j] < 1e-7:
        raise RuntimeError(("unresolved pair", a.x, m @ a.x))
    k = (j + n) % (2*n)
    return (j, solve(m, free | {j}, omit), solve(m, free | {k}, omit | {j}))


def verify(m, tree, free=frozenset(), omit=frozenset()):
    """Check both branches without trusting any solver status."""
    n = len(m) // 2
    if isinstance(tree, tuple):
        j, a, b = tree
        assert j not in free | omit and 0 <= j < 2*n
        u, x = verify(m, a, free | {j}, omit)
        v, y = verify(m, b, free | {(j+n) % (2*n)}, omit | {j})
        return u + v, 1 + max(x, y)
    assert covers(m, free, omit, tree)
    return 1, 0


def run():
    pivot()
    for rows in (G13, G17, G21, G26):
        m = pair(graph(rows))
        print(len(rows), "vertices (leaves, depth)", verify(m, solve(m)))
    a = graph(G13)
    hist = Counter()
    for k in range(4, len(a) + 1):
        for idx in combinations(range(len(a)), k):
            h = a[np.ix_(idx, idx)]
            if connected_components(h, connection="strong", return_labels=False) == 1:
                m = pair(h)
                hist[verify(m, solve(m))[0]] += 1
    assert sum(hist.values()) == 925
    print("G13 strong induced subgraphs by leaf count", sorted(hist.items()))


if __name__ == "__main__":
    run()
