"""Enumerate saturated marked-square extensions, and compare their two balance cones."""

from collections import Counter
from fractions import Fraction
from itertools import product

import numpy as np
from scipy.optimize import linprog


def positive(matrix):
    """Solve the homogeneous equalities with every coordinate at least one."""
    result = linprog(np.zeros(matrix.shape[1]), A_eq=matrix,
                     b_eq=np.zeros(matrix.shape[0]), bounds=(1, None))
    if result.status == 2:
        return None
    result_success = result.success
    assert result_success, result.message
    weights = [Fraction(float(x)).limit_denominator(1000000) for x in result.x]
    assert all(sum(int(a) * w for a, w in zip(row, weights)) == 0 for row in matrix)
    assert all(x >= 1 for x in weights)
    return tuple(str(x) for x in weights)


def saturated(rows):
    n = len(rows)
    for i, row in enumerate(rows):
        reachable = row | (1 << i)
        for j in range(n):
            if row >> j & 1:
                reachable |= rows[j]
            if rows[j] >> i & 1:
                reachable |= 1 << j
        if reachable != (1 << n) - 1:
            return False
    return True


def extensions(rows, lower):
    n = len(rows)
    for incident in product(range(3), repeat=n):
        signature = incident[:4]
        if signature < lower:
            continue
        into = sum(1 << i for i, s in enumerate(incident) if s == 1)
        out = sum(1 << i for i, s in enumerate(incident) if s == 2)
        if any((out >> i & 1) and (row & into) for i, row in enumerate(rows)):
            continue
        yield tuple(row | ((into >> i & 1) << n) for i, row in enumerate(rows)) + (out,), signature


def check(rows, stats):
    n = len(rows)
    stats["candidates"] += 1
    if not saturated(rows):
        return
    stats["saturated"] += 1
    adj = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)
    neutral = np.ones((n, n), dtype=int) - np.eye(n, dtype=int) - adj - adj.T
    a = adj - neutral
    if not (w := positive(a)):
        return
    stats["positive_out"] += 1
    if not (p := positive(a.T)):
        return
    stats["both_positive"] += 1
    if not (common := positive(np.vstack((a, a.T)))):
        stats["no_common"] += 1
        if stats["no_common"] <= 5:
            print("incompatible", n, rows, "out", w, "in", p, flush=True)
    elif len(set(common)) > 1:
        stats["nonuniform_common"] += 1
        if stats["nonuniform_common"] == 1:
            print("nonuniform compatible", n, rows, common, flush=True)


def search(n):
    stats = Counter()
    def visit(rows, lower):
        if len(rows) == n:
            check(rows, stats)
            return
        for extended, signature in extensions(rows, lower):
            visit(extended, signature)
    visit((2, 4, 8, 1), ())
    print("order", n, dict(stats), flush=True)


if __name__ == "__main__":
    for size in range(4, 8):
        search(size)
