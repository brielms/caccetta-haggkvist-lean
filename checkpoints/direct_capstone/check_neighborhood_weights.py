"""Exact controls for the degree window and the translated quadratic potential."""
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random

import numpy as np
from scipy.optimize import linprog


def matrix(rows):
    return np.array([[mask >> j & 1 for j in range(len(rows))] for mask in rows])


def circulant(n, r):
    return matrix([sum(1 << ((i + j) % n) for j in range(1, r + 1)) for i in range(n)])


def layers(a, q):
    """Shortest distances 2 through q-1."""
    reach = a.copy()
    for _ in range(2, q):
        reach |= (reach @ a > 0)
    return reach * (1 - a) * (1 - np.eye(len(a), dtype=int))


def degree_certificate(a, q):
    """Recover a rational dual and check its sign using integer arithmetic."""
    n = len(a)
    score = layers(a, q) + a.T - (q - 1) * a
    dual = np.c_[score.T, q * a.T, -q * a.T - np.eye(n, dtype=int)]
    masses = [[1] * n + [0] * n + [1] * n, [0] * n + [1] * n + [-1] * n]
    if min(score.sum(axis=0)) >= 0:
        return np.ones(n, dtype=int), np.zeros(n, dtype=int), np.zeros(n, dtype=int)
    answer = linprog([1] * n + [0] * (2 * n), A_ub=-dual, b_ub=np.zeros(n),
                     A_eq=masses, b_eq=[1, 0])
    assert answer.success, answer.message
    values = [Fraction(float(x)).limit_denominator(10**6) for x in answer.x]
    scale = lcm(*(x.denominator for x in values))
    v = np.array([int(x * scale) for x in values], dtype=object)
    p, alpha, beta = np.split(v, 3)
    assert min(v) >= 0 and sum(alpha) == sum(beta) and sum(p) + sum(beta) > 0
    assert min(dual.astype(object) @ v) >= 0
    return p, alpha, beta


def psi(m, s):
    b = min(m, abs(s))
    return abs(s) * b - Fraction(b * b, 2)


def terms(a, weights):
    w = np.array(weights, dtype=int)
    return int(w @ (layers(a, 3) - a) @ w), list(map(int, (a - a.T) @ w))


def defect(a, w, t):
    delta, h = terms(a, w)
    return delta + sum(psi(k, v + t) for k, v in zip(w, h)) - psi(sum(w), t)


def min_defect(a, w):
    """Minimize exactly over every real offset, including interior stationary points."""
    delta, h = terms(a, w)
    m = sum(w)
    points = sorted({-m, m, *(s * k - v for k, v in zip(w, h) for s in (-1, 1))})

    def derivative(t):
        return sum(max(-k, min(k, t + v)) for k, v in zip(w, h)) - t

    candidates = list(points)
    for lo, hi in zip(points, points[1:]):
        left, right = derivative(lo), derivative(hi)
        if left < 0 < right:
            candidates.append(lo + Fraction(-left * (hi - lo), right - left))
    return min(delta + sum(psi(k, v + t) for k, v in zip(w, h)) - psi(m, t)
               for t in candidates)


def substitute(base, fibers):
    types = [i for i, b in enumerate(fibers) for _ in b]
    a = base[np.ix_(types, types)].copy()
    k = 0
    for b in fibers:
        a[k:k + len(b), k:k + len(b)] = b
        k += len(b)
    return a


def mixed_certificate(a, w):
    """Keep every original successor and fill each row to degree seven with copies."""
    extra = max(a.sum(axis=1)) - a.sum(axis=1)
    chosen = a.argmax(axis=1)  # Least successor of each type.
    sizes = np.ones(len(a), dtype=int)
    for j, k in zip(chosen, extra):
        sizes[j] = max(sizes[j], k + 1)
    first = np.r_[0, np.cumsum(sizes)[:-1]]
    types = np.repeat(np.arange(len(a)), sizes)
    b = np.zeros((len(types), len(types)), dtype=int)
    for v, i in enumerate(types):
        b[v, first[a[i] > 0]] = 1
        start = first[chosen[i]] + 1
        b[v, start:start + extra[i]] = 1
    assert len(b) == 30 and set(b.sum(axis=1)) == {7}
    assert not np.diag(b @ b).any() and not np.diag(b @ b @ b).any()
    score = layers(b, 3) + b.T - 2 * b
    weights = np.ones(len(b), dtype=int)
    weights[first] += 1000 * np.array(w)
    assert max(score @ weights) == -993
    # p = e0 + e3 + e13 + e25, alpha = e25, beta = e24.
    slack = score[[0, 3, 13, 25]].sum(axis=0) + 3 * (b[25] - b[24])
    slack[24] -= 1
    assert {i: k for i, k in enumerate(slack) if k} == {
        11: 2, 12: 2, 20: 1, 21: 1, 22: 1, 26: 1, 28: 1}
    return b


def seeded_degree_graphs():
    rng = Random(2179)
    for q in (3, 4, 5):
        for _ in range(480):
            n = rng.randrange(6, 14)
            rows = [1 << ((i + 1) % n) for i in range(n)]
            pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
            rng.shuffle(pairs)
            for i, j in pairs:
                if rng.random() < 0.35:
                    continue
                seen = 1 << j
                for _ in range(q - 1):
                    expanded = seen
                    for k, row in enumerate(rows):
                        if seen & (1 << k):
                            expanded |= row
                    seen = expanded
                if not seen & (1 << i):
                    rows[i] |= 1 << j
            yield matrix(rows), q


def test_degree_windows():
    for a, q in seeded_degree_graphs():
        degree_certificate(a, q)
    print("1,440 seeded strongly connected q-free graphs passed the exact dual check.")


def run():
    ce = [7056, 8, 7088, 1125, 2818, 7057, 4916, 2, 2690, 2178, 4436, 130, 18]
    w = [105, 1219, 206, 1390, 370, 282, 286, 137, 263, 95, 454, 96, 485]
    a = matrix(ce)
    assert not np.diag(a @ a @ a).any() and not np.diag(a @ a).any()
    assert ((layers(a, 3) + a.T - 2 * a) @ w).tolist() == [
        -1, -1, -2, -1, -1, -1, -1, -1, -1, -2, -1, -1, -1]
    assert terms(a, w)[0] == -5689
    assert min_defect(a, w) >= 0
    controls = [(mixed_certificate(a, w), 3)]
    for n in range(13, 17):
        if n > 13:
            ce[1 if n == 14 else n - 2] = 1 << (n - 1)
            ce.append(8)
        assert ce[11] == (ce[7] | (1 << 7))
        controls.append((matrix(ce), n - 10))
    a8 = ('01101000', '00110000', '00011000', '10001100',
          '00000110', '00100011', '01000001', '11000000')
    controls.extend([(np.array([list(map(int, row)) for row in a8]), 3),
                     (matrix([44, 1, 24, 176, 130, 208, 6, 66]), 3)])
    for q, r in product(range(3, 8), range(1, 7)):
        a = circulant(q * r + 1, r)
        assert ((layers(a, q) + a.T - (q - 1) * a).sum(axis=1) == 0).all()
        controls.append((a, q))
    for r in range(1, 8):
        a = circulant(2 * r + 1, r)
        assert terms(a, [1] * len(a))[0] == 0
        controls.append((a, 3))
    euler = matrix([18, 4, 8, 1, 32, 64, 1])  # Two squares sharing vertex zero.
    assert terms(euler, [1] * 7) == (2, [0] * 7)
    controls.append((euler, 3))
    masses = [7, 6, 7, 8]
    fibers = [circulant(m, 8 - masses[(i + 1) % 4]) for i, m in enumerate(masses)]
    lifted = substitute(circulant(4, 1), fibers)
    assert set(lifted.sum(axis=1)) == {8} and set(lifted.sum(axis=0)) == {6, 8, 10}
    assert not np.diag(lifted @ lifted @ lifted).any()
    controls.append((lifted, 3))
    rng = Random(603)
    for a, q in controls:
        degree_certificate(a, q)
        assert min_defect(a, [rng.randrange(1, 12) for _ in a]) >= 0
    print(f"{len(controls)} degree certificates verified with integer arithmetic.")
    for bits in product((0, 1), repeat=10):
        a = np.zeros((5, 5), dtype=int)
        for (i, j), bit in zip(combinations(range(5), 2), bits):
            a[i, j], a[j, i] = bit, 1 - bit
        assert min_defect(a, [1, 2, 3, 4, 5]) >= 0
    base = circulant(4, 1)
    fibers = [euler, circulant(3, 1), matrix([2, 0]), matrix([0])]
    lifted = substitute(base, fibers)
    weights = [[rng.randrange(1, 9) for _ in b] for b in fibers]
    masses = list(map(sum, weights))
    _, h = terms(base, masses)
    for t in range(-sum(masses), sum(masses) + 1):
        rhs = defect(base, masses, t) + sum(defect(b, w, t + s)
              for b, w, s in zip(fibers, weights, h))
        assert rhs == defect(lifted, sum(weights, []), t)
    print("All offsets checked on 1,024 tournaments. Substitution identity verified.")


if __name__ == '__main__':
    run()
    test_degree_windows()
