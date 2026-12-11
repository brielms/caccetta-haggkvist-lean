"""Search for the two alternatives of DegreeProduct in PairedCuts.lean.

Rows are bit masks of outgoing neighbors. SciPy only proposes vectors.
The returned weights and every inequality are checked with Python integers.
"""

from fractions import Fraction
from math import gcd, lcm
from random import Random

import numpy as np
from scipy.optimize import linprog


def q_free(rows, q):
    """Check positive closed walks through length q using bit sets."""
    for i in range(len(rows)):
        layer = 1 << i
        for _ in range(q):
            nxt = 0
            while layer:
                bit = layer & -layer
                nxt |= rows[bit.bit_length() - 1]
                layer ^= bit
            if nxt & (1 << i):
                return False
            layer = nxt
    return True


def slacks(rows, q, p, v):
    """Two blocks of the symmetric matrix, evaluated independently of NumPy."""
    n = len(rows)
    a = [sum(p) - p[i] - q * sum(v[j] for j in range(n) if rows[i] & (1 << j))
         for i in range(n)]
    b = [sum(v) - v[j] - q * sum(p[i] for i in range(n) if rows[i] & (1 << j))
         for j in range(n)]
    return a + b


def proposals(x, gap, margin):
    """Round strict points or reconstruct a boundary ray from its tight rows."""
    if margin:
        for scale in (1, 100, 100_000, 10_000_000):
            yield [round(float(t) * scale) for t in x]
    for cap in (100, 10_000, 1_000_000):
        weights = [Fraction(float(t)).limit_denominator(cap) for t in x]
        scale = lcm(*(t.denominator for t in weights))
        yield [int(t * scale) for t in weights]
    if not margin:
        from sympy import Matrix

        active = np.vstack([gap[abs(gap @ x) < 1e-9], np.eye(len(x))[abs(x) < 1e-9]])
        basis = Matrix(active.astype(int)).nullspace()
        if len(basis) == 1:
            scale = lcm(*(int(t.q) for t in basis[0]))
            z = [int(t * scale) for t in basis[0]]
            yield z if sum(z) > 0 else [-t for t in z]


def solve(rows, q):
    """Return ('certificate', p, v) or ('overload', r, w), or raise on uncertainty."""
    n = len(rows)
    if n < 2 or q < 1 or any(row < 0 or row >= 1 << n for row in rows):
        raise ValueError("Invalid graph order, row or cutoff")
    a = np.array([[(row >> j) & 1 for j in range(n)] for row in rows], dtype=float)
    off = np.ones((n, n)) - np.eye(n)
    gap = np.block([[off, -q * a], [-q * a.T, off]])
    ones = np.ones(2 * n)

    for kind, sign, floor, margin in [('certificate', 1, 0, 1), ('certificate', 1, 0, 0),
                                      ('overload', -1, 1, 1)]:
        # Minimize the combined mass. A nonzero certificate scales to mass one,
        # and a strict obstruction scales to entries and margins at least one.
        result = linprog(ones, A_ub=np.vstack([-sign * gap, -ones]),
                         b_ub=np.r_[-margin * ones, -1], bounds=(floor, None),
                         method="highs")
        if not result.success:
            continue
        for z in proposals(result.x, gap, margin):
            if min(z) < floor or sum(z) == 0:
                continue
            divisor = gcd(*z)
            z = [t // divisor for t in z]
            p, v = z[:n], z[n:]
            if all(sign * t >= floor for t in slacks(rows, q, p, v)):
                return kind, p, v
    raise ArithmeticError(f"No exact witness recovered at q={q} on rows {rows}")


def maximal_graph(n, q, rng):
    """Start from a directed n-cycle and greedily add admissible arcs."""
    rows = [1 << ((i + 1) % n) for i in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(n)
             if i != j and not rows[i] & (1 << j)]
    rng.shuffle(pairs)
    for i, j in pairs:
        rows[i] |= 1 << j
        if not q_free(rows, q):
            rows[i] ^= 1 << j
    return rows


def check():
    rng = Random(20261211)
    # Prime order eight, then CE13 through CE16 from check_deletion_balance.py.
    examples = [(3, [44, 1, 24, 176, 130, 208, 6, 66])]
    ce = [7056, 8, 7088, 1125, 2818, 7057, 4916, 2, 2690, 2178, 4436, 130, 18]
    for q in range(3, 7):
        examples.append((q, ce.copy()))
        ce[1 if q == 3 else -1] = 1 << len(ce)
        ce.append(8)
    for q, rows in examples:
        kind, p, v = solve(rows, q)
        assert q_free(rows, q) and kind == 'certificate'
        print(f"n={len(rows)} q={q} p={p} v={v}")

    for q in range(3, 9):
        short = [1 << ((i + 1) % q) for i in range(q)]
        assert not q_free(short, q) and solve(short, q)[0] == 'overload'
        for d in range(1, 6):
            n = q * d + 1
            rows = [sum(1 << ((i + k) % n) for k in range(1, d + 1)) for i in range(n)]
            kind, p, v = solve(rows, q)
            assert q_free(rows, q) and kind == 'certificate' and not any(slacks(rows, q, p, v))
        for trial in range(40):
            rows = maximal_graph(q + 2 + trial % 12, q, rng)
            assert q_free(rows, q)
            kind, p, v = solve(rows, q)
            if kind == 'overload':
                raise AssertionError((q, rows, p, v))
        print(f"q={q} verified 40 maximal samples, five tight circulants and one forbidden cycle")


if __name__ == '__main__':
    check()
