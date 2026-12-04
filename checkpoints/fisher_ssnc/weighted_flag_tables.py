"""Coefficient tables for induced, directed-triangle-free flags of orders up to four.

A pair in lexicographic order is 0 for a missing pair, 1 for a forward arc, and
2 for a backward arc. Variables are probabilities of a specified labelled graph.
"""

from functools import lru_cache
from itertools import combinations, permutations, product

import numpy as np


@lru_cache(None)
def pairs(n):
    return tuple(combinations(range(n), 2))


@lru_cache(None)
def patterns(n):
    allowed = []
    for word in product(range(3), repeat=len(pairs(n))):
        edge = dict(zip(pairs(n), word))
        if all(
            (edge[a, b], edge[a, c], edge[b, c]) not in ((1, 2, 1), (2, 1, 2))
            for a, b, c in combinations(range(n), 3)
        ):
            allowed.append(word)
    return tuple(allowed)


@lru_cache(None)
def permute(word, order):
    rel = dict(zip(pairs(len(order)), word))
    return tuple(
        rel[i, j] if i < j else (-rel[j, i]) % 3
        for a, b in pairs(len(order))
        for i, j in [(order[a], order[b])]
    )


@lru_cache(None)
def canonical(n, word):
    return min(permute(word, order) for order in permutations(range(n)))


class Tables:
    def __init__(self, n):
        self.n = n
        self.words = sorted({canonical(n, word) for word in patterns(n)})
        self.index = {w: i for i, w in enumerate(self.words)}
        self.lab = np.array(patterns(n), dtype=np.int8)
        self.ids = np.array([self.index[canonical(n, w)] for w in patterns(n)])
        self.width = len(self.words)
        self.cols = {e: i for i, e in enumerate(pairs(n))}
        self.total = self.event({})

    def event(self, spec):
        mask = np.ones(len(self.lab), dtype=bool)
        for pair, relation in spec.items():
            mask &= self.lab[:, self.cols[pair]] == relation
        return np.bincount(self.ids[mask], minlength=self.width)

    def equalities(self):
        """Rows L-rho*R enforce constant outdegree at root 0 against every flag."""
        m = self.n - 1
        left, right = [], []
        for w in patterns(m):
            spec = dict(zip(pairs(m), w))
            left.append(self.event(dict(spec) | {(0, m): 1}))
            right.append(self.event(spec))
        return np.array(left), np.array(right)

    def grams(self):
        """The singleton root and each two-root type, in a spanning flag basis."""
        root1 = [None, 1, 2]
        yield np.array(
            [
                [
                    self.event(
                        {(0, k + 1): u for k, u in enumerate((a, b)) if u is not None}
                    )
                    for b in root1
                ]
                for a in root1
            ]
        )
        if self.n != 4:
            return
        for relation in (0, 1):
            extensions = [
                (a, b)
                for a, b in product(range(3), repeat=2)
                if (relation, a, b) in patterns(3)
            ]
            yield np.array(
                [
                    [
                        self.event(
                            {
                                (0, 1): relation,
                                (0, 2): a,
                                (1, 2): b,
                                (0, 3): c,
                                (1, 3): d,
                            }
                        )
                        for c, d in extensions
                    ]
                    for a, b in extensions
                ]
            )

    def density(self, masses, word, n):
        return sum(
            int(c) * p for c, p in zip(self.event(dict(zip(pairs(n), word))), masses)
        )
