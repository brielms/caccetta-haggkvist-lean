"""Classify balance on a small support, allowing external targets and intermediates."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

import numpy as np
from scipy.optimize import linprog


def classify(k):
    pairs = list(combinations(range(k), 2))
    relabel = list(permutations(range(k)))
    seen = set()
    counts = Counter()
    for pattern in product((0, 1, -1), repeat=len(pairs)):
        if pattern in seen:
            continue
        edge = np.zeros((k, k), dtype=int)
        for (i, j), val in zip(pairs, pattern):
            edge[i, j], edge[j, i] = val, -val
        seen.update(tuple(edge[s[i], s[j]] for i, j in pairs) for s in relabel)
        positive = (edge > 0).astype(int)
        if np.trace(positive @ positive @ positive):
            continue
        counts['oriented triangle-free'] += 1
        neutral = (edge == 0).astype(int) - np.eye(k, dtype=int)
        signed = (positive - neutral).T
        # Maximize the smallest supported mass under column balance.
        result = linprog([0] * k + [-1],
                         A_ub=np.column_stack((-np.eye(k), np.ones(k))), b_ub=np.zeros(k),
                         A_eq=np.column_stack((np.vstack((signed, np.ones(k))), np.zeros(k + 1))),
                         b_eq=[0] * k + [1], bounds=(0, None), method='highs')
        if not result.success or result.x[-1] <= 1e-9:
            continue
        counts['positive balance'] += 1
        weights = tuple(Fraction(float(x)).limit_denominator(10000) for x in result.x[:k])
        assert sum(weights) == 1 and min(weights) > 0
        assert all(sum(int(m) * x for m, x in zip(row, weights)) == 0 for row in signed)
        # Given these weights, which external target signatures are possible
        # before testing two-step reach or arcs between external targets?
        types = []
        for sig in product((-1, 0, 1), repeat=k):
            # +1 denotes a supporting row hitting the target; -1 is neutrality.
            if sum(x * a for x, a in zip(weights, sig)) != 0:
                continue
            if any(sig[i] == 1 and sig[j] == 0 and positive[j, i] for i in range(k) for j in range(k)):
                continue
            types.append([int(a == 1) for a in sig])
        # Maximize the minimum fraction of outgoing targets in the support.
        vertices = np.array(types)
        cover = linprog([0] * len(types) + [-1], A_ub=np.column_stack((-vertices.T, np.ones(k))),
                        b_ub=np.zeros(k), A_eq=[[1] * len(types) + [0]], b_eq=[1], bounds=(0, None))
        arcs = [(i, j) for i in range(k) for j in range(k) if positive[i, j]]
        print('support', k, 'arcs', arcs, 'weights', list(map(str, weights)),
              'target-density LP', Fraction(float(cover.x[-1])).limit_denominator(10000), flush=True)
    print('support', k, 'isomorphism classes', dict(counts), flush=True)


if __name__ == '__main__':
    for order in (3, 4, 5):
        classify(order)
