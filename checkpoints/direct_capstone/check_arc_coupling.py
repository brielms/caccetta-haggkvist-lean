"""Check arc couplings, a strict separating price and the deletion example.

Run with Python, NumPy, SciPy and SymPy alongside check_degree_product.py.
Only integer-verified vectors count. The solver's status alone is inconclusive.
"""

from math import gcd
from random import Random

import numpy as np
from scipy.optimize import linprog

from check_degree_product import maximal_graph, proposals, q_free, slacks


def coupling(rows, q, radius=1):
    """Try distributions on ordered pairs joined by a walk of length 1..radius."""
    n = len(rows)
    if radius < 1 or n < 2 or any(row < 0 or row >= 1 << n for row in rows):
        raise ValueError("Invalid radius, order or row")
    a = np.array([[(row >> j) & 1 for j in range(n)] for row in rows], dtype=int)
    off = np.ones((n, n), dtype=int) - np.eye(n, dtype=int)
    gap = np.block([[off, -q * a], [-q * a.T, off]])
    allowed = a.copy()
    for _ in range(1, radius):
        allowed = np.minimum(1, a + allowed @ a)
    tails, heads = allowed.nonzero()
    if not len(tails):
        return 'separator', ([0] * n, [0] * n)
    columns = gap[:, heads] + gap[:, n + tails]
    for kind, matrix, margin in [('coupling', columns, 1), ('coupling', columns, 0),
                                 ('separator', -columns.T, 1)]:
        height, width = matrix.shape
        answer = linprog(np.ones(width), A_ub=np.vstack([-matrix, -np.ones(width)]),
                         b_ub=np.r_[-margin * np.ones(height), -1], method='highs')
        if not answer.success:
            continue
        for weights in proposals(answer.x, matrix, margin):
            if min(weights) < 0 or not sum(weights):
                continue
            divisor = gcd(*weights)
            z = [t // divisor for t in weights]
            if kind == 'separator':
                slack = slacks(rows, q, z[:n], z[n:])
                if all(slack[j] + slack[n+i] < 0 for i, j in zip(tails, heads)):
                    return kind, (z[:n], z[n:])
            else:
                p, v = [0] * n, [0] * n
                for i, j, weight in zip(tails, heads, z):
                    p[j] += weight
                    v[i] += weight
                if min(slacks(rows, q, p, v)) >= 0:
                    return kind, [(int(i), int(j), k) for i, j, k in zip(tails, heads, z) if k]
    raise ArithmeticError(f"Unresolved at q={q} on rows {rows}")


def check_deletions():
    # Each retained path a -> b -> c accepts v=3e_a. All full certificates
    # are uniform, which would force all four coefficients to agree via v.
    rows = [2, 4, 8, 1]
    total = [0] * 4
    for u in range(4):
        a, b, c = ((u+k) % 4 for k in range(1, 4))
        p, v = [0] * 4, [0] * 4
        v[a], p[c] = 3, 3
        if u == 0:
            p[b], p[c] = 1, 2
        g = slacks(rows, 3, p, v)
        assert all(g[i] >= 0 and g[4+i] >= 0 for i in range(4) if i != u)
        total = [x + y for x, y in zip(total, p)]
    assert len(set(total)) > 1


def check():
    check_deletions()
    rows = [7056, 8192, 7088, 1125, 2818, 7057, 4916, 2,
            2690, 2178, 4436, 130, 18, 16384, 32768, 8]
    assert q_free(rows, 6)
    r = [0, 0, 481, 3106, 0, 3106, 2625, 0, 1312, 1312, 0, 0, 0, 5775, 1822, 0]
    w = [0, 0, 2887, 0, 3106, 0, 0, 0, 219, 0, 0, 2887, 0, 0, 2625, 5909]
    g = slacks(rows, 6, r, w)
    assert max(g[j] + g[16+i] for i in range(16) for j in range(16) if (rows[i] >> j) & 1) == -94
    assert coupling(rows, 6)[0] == 'separator'
    assert coupling(rows, 6, 2)[0] == 'coupling'
    print("Four-cycle deletion obstruction and both CE16 outcomes verified")
    rng = Random(20261211)
    for q in range(3, 9):
        for trial in range(40):
            graph = maximal_graph(q + 2 + trial % 12, q, rng)
            assert q_free(graph, q) and coupling(graph, q)[0] == 'coupling'
        print(f"q={q} verified 40 maximal samples")


if __name__ == '__main__':
    check()
