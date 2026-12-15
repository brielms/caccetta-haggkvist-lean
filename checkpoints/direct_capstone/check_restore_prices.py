"""Exact checks for restoring one deletion. Run on Colab without -O."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

from check_graph_discounts import NINE
from check_neighborhood_weights import circulant, matrix
from check_pivot_routing import flat_weights, square_candidates
from check_ranked_corners import EIGHT, PRIME12A, PRIME12B

COMPLETION = [130, 388, 88, 112, 33, 259, 17, 268, 68]
MIXED = [130, 36, 72, 81, 546, 324, 129, 274, 524, 71]
SIX = [34, 4, 48, 18, 1, 8]


def saturated(a):
    n = len(a)
    assert n >= 1 and np.all((a == 0) | (a == 1))
    assert not np.trace(a) and not np.trace(a @ a) and not np.trace(a @ a @ a)
    assert np.all(np.eye(n) + a + a.T + (a @ a > 0) > 0)


def delete(a, x):
    h = [i for i in range(len(a)) if i != x]
    b = a[np.ix_(h, h)].copy()
    add = (1-b-b.T-np.eye(len(h), dtype=int)) * (b.T @ b.T == 0)
    assert np.all(add <= np.outer(a[x, h], a[h, x]))
    b += add
    saturated(b)
    return h, np.eye(len(h), dtype=int) + 3*b - 1


def integral(row):
    # Check every proposed LP certificate exactly after clearing denominators.
    v = [Fraction(float(x)).limit_denominator(10**7) for x in row]
    scale = lcm(*(x.denominator for x in v))
    return np.array([int(x*scale) for x in v], dtype=object), scale


def optimize(n, c, d=None, e=None):
    # Minimize d.z over child prices, optionally on the face c.z=e.
    rows, rhs = [np.ones(len(n))], [1]
    if e is not None:
        rows.append(c)
        rhs.append(float(e))
    if d is None:
        d = c
    res = linprog(d, A_ub=n.T, b_ub=np.zeros(len(n)),
                  A_eq=rows, b_eq=rhs, method="highs")
    if not res.success:
        raise ValueError(res.message)
    p, b = integral(res.x)
    assert min(p) >= 0 and sum(p) == b and max(p @ n) <= 0
    if e is not None:
        assert p @ c == b*e
    val = Fraction(p @ d, b)
    dual, den = integral([*-res.ineqlin.marginals, *res.eqlin.marginals])
    u, alpha = dual[:len(n)], dual[len(n)]
    beta = dual[-1] if e is not None else 0
    assert min(u) >= 0 and min(den*d.astype(object) + n @ u - beta*c.astype(object)) >= alpha
    assert den*val == alpha + beta*(e or 0)
    return val, p, b


def transfer(a, verbose=False):
    saturated(a)
    H = np.eye(len(a), dtype=int) + 3*a - 1
    choices = []
    for x in range(len(a)):
        h, n = delete(a, x)
        c = H[h, x]
        e, p, b = optimize(n, c)
        z = np.zeros(len(a), dtype=object)
        z[h] = p
        if e <= 0:
            assert max(z @ H) <= 0
            if verbose:
                print("direct", x, z.tolist(), "scale", b)
            return "direct"
        choices.append((e, x, h, n, c, z, b))
    best = min(choices)[0]
    for e, x, h, n, c, z, b in sorted(choices):
        if e != best:
            break
        for u in map(int, np.flatnonzero(a[:, x])):
            diff = list(map(int, np.flatnonzero(a[x]*(1-a[u]))))
            if 2*z[u] < b*e or any(-2*(z @ H[:, j]) < 3*b*e for j in diff):
                continue
            low = optimize(n, c, np.array([int(i == u) for i in h]), e)[0]
            slack = [optimize(n, c, -H[h, j], e)[0] for j in diff]
            if 2*low < e or any(2*s < 3*e for s in slack):
                continue
            move = b*e
            assert move.denominator == 1
            restored = 2*z
            restored[x] += int(move)
            restored[u] -= int(move)
            assert sum(restored) == 2*b and min(restored) >= 0 and max(restored @ H) <= 0
            if verbose:
                print("costs", [str(t[0]) for t in choices])
                print("x", x, "u", u, "lost", diff, "mass >=", low,
                      "slack >=", [str(s) for s in slack], "transfer", e/2)
                print("child", z.tolist(), "scale", b,
                      "parent", restored.tolist(), "scale", 2*b)
            return ("repair", len(diff))
    return "no single donor verified"


def signed_example():
    # Vertex 1 of this particular deletion has two successors 2 and 5.
    a = matrix(MIXED)
    saturated(a)
    h, n = delete(a, 1)
    H = np.eye(len(a), dtype=int) + 3*a - 1
    z = np.array([18, 0, 26, 3, 27, 0, 28, 51, 36, 0], dtype=object)
    assert sum(z) == 189 and min(z) >= 0 and max(z[h] @ n) <= 0
    slack = -z @ H
    assert list(slack) == [78, -99, 55, 0, 0, 108, 74, 0, 0, 0]
    assert list(np.flatnonzero(a[1])) == [2, 5]
    donors = np.flatnonzero(a[:, 1])
    assert list(donors) == [0, 4, 7, 9]
    # Even a single uncovered successor costs 3*99/2, larger than
    # either available slack. Every donor misses at least one.
    assert all(any(not a[i, j] and 2*slack[j] < 3*99 for j in (2, 5)) for i in donors)
    # Only 9 covers vertex 2, but its original budget is zero.
    assert [i for i in donors if a[i, 2]] == [9] and not z[9]
    assert 2*slack[2] < 3*99
    t = np.zeros(len(a), dtype=object)
    t[4], t[9] = 27, 72
    y = 2*z - t
    y[1] += sum(t)
    assert sum(y) == 378 and y[9] == -72 and max(y @ H) <= 0
    w, b = flat_weights(a, 3)
    v, _ = flat_weights(a.T, 3)
    assert min(w) > 0 and min(v) < 0
    assert t @ np.array(w, dtype=object) <= sum(y)*(sum(w)-b)
    print("signed example", y.tolist(), "scale", sum(y))


def escapes(a):
    return [(int(i), int(j), set(map(int, np.flatnonzero(a[j]*(1-a[i])))))
            for i, j in zip(*np.nonzero(a))]


def safe(a):
    return set(range(len(a))) - {next(iter(s)) for _, _, s in escapes(a) if len(s) == 1}


def peel(a, w):
    edges = escapes(a)
    inside = set(range(len(a)))
    while inside:
        light = min(w[j] for j in inside)
        blocked = {next(iter(s)) for i, j, s in edges if i in inside and j in inside
                   and len(s) == 1}
        chosen = next((j for j in sorted(inside) if w[j] == light and j not in blocked), None)
        if chosen is None:
            return False
        inside.remove(chosen)
    return True


def aggregate(a, x, complete=False):
    H = np.eye(len(a), dtype=int) + 3*a - 1
    h = [i for i in range(len(a)) if i != x]
    n = delete(a, x)[1] if complete else H[np.ix_(h, h)]
    # Objective is minus total slack, including the deleted column.
    val, p, scale = optimize(n, H[h].sum(axis=1))
    z = np.zeros(len(a), dtype=object)
    z[h] = p
    assert max((z @ H)[h]) <= 0 and sum(z @ H) == scale*val
    return -val


def aggregate_checks():
    a = matrix(COMPLETION)
    saturated(a)
    assert 8 in safe(a)
    induced = aggregate(a, 8)
    stronger = aggregate(a, 8, True)
    assert induced >= 0 and stronger == Fraction(-1, 7)
    print("total slack", induced, "after adding arcs", stronger)
    for rows in (SIX, EIGHT, NINE, PRIME12A, PRIME12B):
        a = matrix(rows)
        for b in (a, a.T):
            w, _ = flat_weights(b, 3)
            assert min(w) > 0 and peel(b, w)
            assert all(aggregate(b, x) >= 0 for x in safe(b))
    for r in range(1, 5):
        a = circulant(3*r+1, r)
        assert not safe(a) and not peel(a, [1]*len(a))
        # The average load of a child at a tight regular parent is
        # exactly n. This does not supply a safe deletion.
        assert aggregate(a, 0) == 0


def controls():
    signed_example()
    aggregate_checks()
    for rows in [SIX, EIGHT, NINE]:
        assert transfer(matrix(rows), True) == ("repair", 1)


def replay(draws):
    counts, kinds = Counter(), Counter()
    templates = [nx.from_numpy_array(matrix(r), create_using=nx.DiGraph)
                 for r in (SIX, EIGHT, NINE)]
    for seed in (79467, 95529, 16721):
        for a, w, _ in square_candidates(draws, counts, 3, seed):
            if len(set(w)) == 1:
                continue
            answer = transfer(a)
            kinds[answer] += 1
            v, _ = flat_weights(a.T, 3)
            if min(v) > 0:
                kinds["both positive"] += 1
                for g, y in ((a, w), (a.T, v)):
                    if peel(g, y):
                        kinds["peeled"] += 1
                    for x in safe(g):
                        value = aggregate(g, x)
                        kinds["aggregate" if value >= 0 else "negative"] += 1
            if answer != "direct":
                g = nx.from_numpy_array(a, create_using=nx.DiGraph)
                iso = next((len(t) for t in templates if nx.is_isomorphic(g,t)), 0)
                kinds["template", iso] += 1
    print("sweep", dict(counts), dict(kinds))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draws", type=int, default=0)
    parser.add_argument("--rows", type=json.loads)
    args = parser.parse_args()
    if args.rows is not None:
        rows = args.rows
        if not isinstance(rows, list) or len(rows) < 2 or any(
                type(v) is not int or not 0 <= v < (1 << len(rows)) for v in rows):
            raise ValueError("Expected n outgoing row masks")
        print(transfer(matrix(rows), True))
    else:
        controls()
        if args.draws:
            replay(args.draws)
