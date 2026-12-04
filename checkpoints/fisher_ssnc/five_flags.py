"""Collision-aware order-five oriented adjacency flags and rooted subset cuts."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product

import numpy as np
from cdf_finite import DIST, REV, finite_words, permute, step
from scipy.sparse import csr_matrix
from weighted_flag_tables import pairs


@lru_cache(None)
def ext(k, w):
    """Add a new vertex, or identify it with one of the roots."""
    arcs = dict(zip(pairs(k), w))
    out = set()
    for r in product(range(3), repeat=k):
        if all(
            (a != 3 or r[i] == r[j]) and (a, r[i], r[j]) not in ((1, 2, 1), (2, 1, 2))
            for (i, j), a in arcs.items()
        ):
            out.add(r)
    for i in range(k):
        out.add(
            tuple(
                3 if z == i else arcs[z, i] if z < i else REV[arcs[i, z]]
                for z in range(k)
            )
        )
    return tuple(sorted(out))


def joined(k, w, r):
    arc = dict(zip(pairs(k), w)) | {(i, k): r[i] for i in range(k)}
    return tuple(arc[e] for e in pairs(k + 1))


def number(w):
    return sum(int(q) << (2 * i) for i, q in enumerate(w))


class Five:
    def __init__(self):
        words = sorted(joined(4, w, r) for w in finite_words(4) for r in ext(4, w))
        self.lab = np.array(words, dtype=np.uint8)
        self.col = dict(zip(pairs(5), range(10)))
        weights = 4 ** np.arange(10, dtype=np.int32)
        canonical = self.lab @ weights
        rev = np.array(REV, dtype=np.uint8)
        for p in permutations(range(5)):
            inds = [self.col[tuple(sorted((p[i], p[j])))] for i, j in pairs(5)]
            signs = np.array([p[i] > p[j] for i, j in pairs(5)])
            q = self.lab[:, inds].copy()
            q[:, signs] = rev[q[:, signs]]
            canonical = np.minimum(canonical, q @ weights)
        self.reps, self.ids = np.unique(canonical, return_inverse=True)
        self.width = len(self.reps)
        self.total = np.bincount(self.ids)
        self.maps = {}

    def event(self, spec):
        edges = tuple(sorted(self.col[e] for e in spec))
        key = number([spec[pairs(5)[i]] for i in edges])
        if edges not in self.maps:
            ix = self.lab[:, edges] @ (4 ** np.arange(len(edges), dtype=np.int32))
            keys, inv = np.unique(ix, return_inverse=True)
            op = csr_matrix(
                (np.ones(len(ix), dtype=np.int16), (inv, self.ids)),
                shape=(len(keys), self.width),
            )
            self.maps[edges] = (keys, op)
        keys, op = self.maps[edges]
        j = np.searchsorted(keys, key)
        if j == len(keys) or keys[j] != key:
            return np.zeros(self.width, dtype=np.int64)
        return op[j].toarray().ravel().astype(np.int64)


@lru_cache(None)
def table():
    return Five()


def root_reps(k, distinct=False):
    return [
        w
        for w in finite_words(k)
        if (not distinct or 3 not in w)
        and min(permute(w, p) for p in permutations(range(k))) == w
    ]


@lru_cache(None)
def cuts(k, w):
    prof = ext(k, w)
    univ = (1 << len(prof)) - 1
    succ = [
        sum(
            1 << j
            for j, t in enumerate(prof)
            if all(step(DIST[x], DIST[y]) for x, y in zip(s, t))
        )
        for s in prof
    ]
    unions = {0}
    for m in set(succ):
        unions.update(n | m for n in tuple(unions))
    candidates = {}
    for i, s in enumerate(prof):
        if 3 not in s:
            continue
        for rest in unions:
            T = (1 << i) | succ[i] | rest
            if T == univ:
                continue
            S = sum(1 << j for j, v in enumerate(succ) if T >> j & 1 and not (v & ~T))
            pos, neg = T & ~S, univ & ~T
            candidates[pos, neg] = (S, T)
    kept = []
    for p, n in sorted(
        candidates, key=lambda q: (q[0].bit_count() - q[1].bit_count(), q)
    ):
        if not any((a & ~p) == 0 and (n & ~b) == 0 for a, b in kept):
            kept.append((p, n))
    return prof, [(p, n, *candidates[p, n]) for p, n in kept]


@lru_cache(None)
def linear():
    t = table()
    cols = []
    ids = []
    seen = set()

    def add(key, a, b):
        code = (a.tobytes(), b.tobytes())
        if code not in seen:
            seen.add(code)
            ids.append(key)
            cols.append(np.stack([a, b]).astype(np.int16))

    for k in (1, 2, 3, 4):
        for w in root_reps(k):
            spec = dict(zip(pairs(k), w))
            root = t.event(spec)
            for i in range(k):
                add(("degree", k, w, i), t.event(spec | {(i, k): 1}), root)
            prof, masks = cuts(k, w)
            v = np.array(
                [t.event(spec | {(i, k): a for i, a in enumerate(r)}) for r in prof]
            )
            for pos, neg, S, T in masks:
                a = v[[i for i in range(len(prof)) if pos >> i & 1]].sum(axis=0)
                b = a + v[[i for i in range(len(prof)) if neg >> i & 1]].sum(axis=0)
                add(("cut", k, w, S, T), a, b)
    return np.array(cols), ids


@lru_cache(None)
def grams():
    t = table()
    blocks = []
    tags = []
    for k in (1, 2, 3):
        for w in root_reps(k, True):
            ps = ext(k, w)
            base = dict(zip(pairs(k), w))
            entries = [
                [
                    t.event(
                        base
                        | {(i, k): s[i] for i in range(k)}
                        | {(i, k + 1): r[i] for i in range(k)}
                    )
                    for r in ps
                ]
                for s in ps
            ]
            blocks.append(np.array(entries, dtype=np.int16))
            tags.append(("one", k, w))
    # One root, two ordinary vertices per extension; identify swapped extension labels.
    words = finite_words(3)
    F3 = sorted({min(w, permute(w, (0, 2, 1))) for w in words})
    specL = [dict(zip(pairs(3), w)) for w in F3]
    ix = (0, 3, 4)
    specR = [{(ix[i], ix[j]): a for (i, j), a in q.items()} for q in specL]
    blocks.append(
        np.array([[t.event(a | b) for b in specR] for a in specL], dtype=np.int16)
    )
    tags.append(("two", 1, ()))
    return blocks, tags


def variance(rho):
    from math import lcm

    from cdf_variance import margin_bound

    t = table()
    b = rho + F(1, 1000)
    v = margin_bound(rho, b, 64)
    v = F((v * 10**9).__floor__(), 10**9)
    den = lcm((b * b - v).denominator, (2 * b).denominator)
    row = (
        den * t.event({(0, 1): 2, (0, 2): 2}).astype(object)
        - int(2 * b * den) * t.event({(0, 1): 2}).astype(object)
        + int((b * b - v) * den) * t.total.astype(object)
    )
    return row, b, v


if __name__ == "__main__":
    import time
    from collections import Counter

    ts = time.monotonic()
    t = table()
    print(
        "five types",
        len(t.lab),
        len(t.reps),
        sum(3 not in [int(v) // 4**j % 4 for j in range(10)] for v in t.reps),
        flush=True,
    )
    cs, names = linear()
    gs, tags = grams()
    print(
        "five rows",
        cs.shape,
        Counter((k[0], k[1]) for k in names),
        "grams",
        [len(g) for g in gs],
        "seconds",
        time.monotonic() - ts,
        flush=True,
    )
