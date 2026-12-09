"""Check square-diagonal root certificates exactly after an LP proposes the masses."""
from fractions import Fraction
from itertools import combinations
from math import lcm, prod
from random import Random

import numpy as np
from scipy.optimize import linprog

from check_neighborhood_weights import circulant, layers, matrix, mixed_certificate, substitute


def complete(a, rng):
    """Insert each possible arc unless its reverse already has a walk of length 1 or 2."""
    a = a.copy()
    assert not np.diag(a).any() and not np.diag(a @ a).any() and not np.diag(a @ a @ a).any()
    pairs = [(i, j) for i in range(len(a)) for j in range(len(a)) if i != j]
    rng.shuffle(pairs)
    for i, j in pairs:
        if not a[j, i] and not a[j] @ a[:, i]:
            a[i, j] = 1
    assert not np.diag(a @ a @ a).any() and not np.diag(a @ a).any()
    assert np.array_equal(layers(a, 3) + a + a.T + np.eye(len(a), dtype=int),
                          np.ones_like(a))
    return a


def square_certificate(a):
    """A nonnegative integral multiplicity per diagonal. Check every head separately."""
    pairs = [(i, j) for i, j in combinations(range(len(a)), 2) if not (a[i, j] or a[j, i])]
    endpoints = np.zeros((len(a), len(pairs)), dtype=int)
    for k, (i, j) in enumerate(pairs):
        endpoints[[i, j], k] = 1
    load = endpoints + 3 * a.T @ endpoints
    if len(pairs) and max(load.sum(axis=1)) <= 2 * len(pairs):
        counts = [1] * len(pairs)
    else:
        result = linprog(np.zeros(len(pairs)), A_ub=load, b_ub=np.full(len(a), 2),
                         A_eq=[np.ones(len(pairs))], b_eq=[1])
        assert result.success, (a.tolist(), result.message)
        masses = [Fraction(float(x)).limit_denominator(10**7) for x in result.x]
        scale = lcm(*(x.denominator for x in masses))
        counts = [int(scale * x) for x in masses]
    assert sum(counts) > 0 and min(counts) >= 0
    assert max(load.astype(object) @ counts) <= 2 * sum(counts)


def check_arc_overlap(a, w):
    """Both inequalities must be witnessed by the same arc."""
    d, e, b = a @ w, a.T @ w, layers(a, 3) @ w
    tails, heads = np.nonzero(a)
    paid = e[tails] * d[heads] >= d[tails] ** 2
    fits = (d[heads] - b[tails]) * d[heads] <= (d[tails] - d[heads]) ** 2
    assert np.any(paid & fits), (a.tolist(), w.tolist())
    i = tails[np.flatnonzero(paid & fits)[0]]
    assert b[i] + e[i] >= 2 * d[i]


def check_balanced_layers():
    """Transport fails on the regular lift and succeeds on its weighted quotient."""
    base = circulant(4, 1)
    for r in range(4, 17):
        sizes = np.array([r, r-1, r, r-1])
        fibers = [circulant(r, 1) if s == r else np.zeros((s, s), dtype=int) for s in sizes]
        a = substitute(base, fibers)
        assert set(a.sum(axis=0)) == set(a.sum(axis=1)) == {r}
        assert not np.diag(a @ a @ a).any()
        b = layers(a, 3).sum(axis=1)
        assert np.array_equal(b, np.repeat([r+1, r-1, r+1, r-1], sizes))
        assert int(sum(b-r)) == 2
        d, second = base @ sizes, layers(base, 3) @ sizes
        assert np.array_equal(sizes*d, np.full(4, r*(r-1)))
        assert all(second[i] == d[(i+1) % 4] for i in range(4))
        assert sizes @ (second-d) == 2


def check_cyclic_root_weights():
    for q in range(3, 9):
        n = q + 2
        sizes = [q + 1 + (i % 3) for i in range(n)]
        fibers = [circulant(s, i % 2) for i, s in enumerate(sizes)]
        a = substitute(circulant(n, 1), fibers)
        h = [prod(Fraction(1, sizes[(i+k) % n]) ** (q-1-k) for k in range(1, q-1))
             for i in range(n)]
        score = (layers(a, q) + a.T - (q-1)*a).sum(axis=1)
        lhs = sum(h_i * int(row) for h_i, row in zip(np.repeat(h, sizes), score))
        rhs = Fraction(0)
        for i, s in enumerate(sizes):
            following = sizes[(i+1) % n]
            ratios = [h[(i+1) % n] / h[i]] + [
                Fraction(sizes[(i+k) % n], following) for k in range(2, q)]
            assert prod(ratios) == 1 and sum(ratios) >= q-1
            rhs += s * h[i] * following * (sum(ratios) - (q-1))
        assert lhs == rhs


def check_branching_root_weights():
    for q in range(3, 9):
        n = 3 * (q+1)
        a = np.zeros((n, n), dtype=int)
        for i in range(n):
            following = 3 * ((i//3 + 1) % (q+1))
            a[i, following + i%3] = 1
            if i%2:
                a[i, following + (i+1)%3] = 1
        w = np.array([1 + (7*i) % 11 for i in range(n)])
        d = a @ w
        h = [Fraction(1)] * n
        for power in range(1, q-1):
            h = [min(h[j] for j in np.flatnonzero(row)) / int(d[i])**power
                 for i, row in enumerate(a)]
        second_onward = layers(a, q) @ w
        for i in range(n):
            forward = sum(int(w[j]) * h[j] for j in np.flatnonzero(a[i]))
            assert forward + h[i] * int(second_onward[i]) >= (q-1) * int(d[i]) * h[i]
        score = second_onward + a.T @ w - (q-1)*d
        assert sum(h[i] * int(w[i]*score[i]) for i in range(n)) >= 0


def run():
    rng = Random(35179)
    ce = [7056, 8, 7088, 1125, 2818, 7057, 4916, 2, 2690, 2178, 4436, 130, 18]
    weights = [105, 1219, 206, 1390, 370, 282, 286, 137, 263, 95, 454, 96, 485]
    samples = [mixed_certificate(matrix(ce), weights), matrix([44, 1, 24, 176, 130, 208, 6, 66]),
               matrix([18, 4, 8, 1, 32, 64, 1])]
    for n in range(13, 17):
        if n > 13:
            ce[1 if n == 14 else n - 2] = 1 << (n - 1)
            ce.append(8)
        samples.append(matrix(ce))
    sizes = [7, 6, 7, 8]
    samples.append(substitute(circulant(4, 1),
                              [circulant(s, 8 - sizes[(i + 1) % 4]) for i, s in enumerate(sizes)]))
    samples.extend(circulant(3*r + 1, r) for r in range(1, 10))
    for a in samples:
        completed = complete(a, rng)
        square_certificate(completed)
        check_arc_overlap(completed, np.ones(len(a), dtype=int))
        check_arc_overlap(completed, np.array([rng.randrange(1, 16) for _ in a]))
    six = matrix([2, 20, 8, 17, 32, 5])
    assert np.array_equal(complete(six, rng), six)
    even = np.array([1, 0, 1, 0, 1, 0])
    assert (even + 3 * six @ even).tolist() == [1, 6, 1, 6, 1, 6]
    assert max(even + 3 * six.T @ even) == sum(even)
    fano = np.zeros((14, 14), dtype=int)
    for i in range(7):
        for j in range(7):
            arc = (j - i) % 7 in (0, 1, 3)
            fano[i, 7+j], fano[7+j, i] = int(arc), int(not arc)
    assert np.array_equal(complete(fano, rng), fano)
    for i, j in combinations(range(14), 2):
        assert fano[i, j] or fano[j, i] or fano[i] @ fano[j] > 0
    square_certificate(fano)
    for _ in range(1200):
        n = rng.randrange(5, 22)
        completed = complete(circulant(n, 1), rng)
        square_certificate(completed)
        check_arc_overlap(completed, np.array([rng.randrange(1, 16) for _ in completed]))
    check_balanced_layers()
    check_cyclic_root_weights()
    check_branching_root_weights()
    print(f"Checked {len(samples)} named completions, both obstructions, and 1,200 seeded completions.")


if __name__ == "__main__":
    run()
