"""Finite four-label minimax model including repeated vertices, with cut provenance for Lean."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product

import numpy as np
from cdf_solve import solve
from cdf_universal import step
from weighted_flag_tables import pairs

# 0 nonadjacent, 1 forward, 2 backward, 3 equal.
DIST = ((2, 2), (1, 3), (3, 1), (0, 0))
REV = (0, 2, 1, 3)


@lru_cache(None)
def finite_words(n):
    if n < 2:
        return ((),)
    out = []
    for w in product(range(4), repeat=len(pairs(n))):
        data = dict(zip(pairs(n), w))
        d = {(i, i): 3 for i in range(n)}
        for (i, j), v in data.items():
            d[i, j] = v
            d[j, i] = REV[v]
        if all(
            (d[i, j] != 3 or d[i, k] == d[j, k])
            and not (d[i, j] == d[j, k] == d[k, i] == 1)
            for i, j, k in permutations(range(n), 3)
        ):
            out.append(w)
    return tuple(out)


def permute(w, p):
    d = dict(zip(pairs(len(p)), w))
    return tuple(
        d[p[i], p[j]] if p[i] < p[j] else REV[d[p[j], p[i]]] for i, j in pairs(len(p))
    )


class Finite:
    def __init__(self):
        ww = finite_words(4)
        self.words = sorted(
            {min(permute(w, p) for p in permutations(range(4))) for w in ww}
        )
        indices = {
            w: i
            for i, v in enumerate(self.words)
            for w in [permute(v, p) for p in permutations(range(4))]
        }
        self.ids = np.array([indices[w] for w in ww])
        self.width = len(self.words)
        self.lab = np.array(ww)
        self.total = self.event({})

    def event(self, spec):
        hit = np.ones(len(self.lab), dtype=bool)
        for e, r in spec.items():
            hit &= self.lab[:, pairs(4).index(e)] == r
        return np.bincount(self.ids[hit], minlength=self.width)


@lru_cache(None)
def table():
    return Finite()


@lru_cache(None)
def extensions(k, w):
    base = dict(zip(pairs(k), w))
    ww = set(finite_words(k + 1))
    return tuple(
        r
        for r in product(range(4), repeat=k)
        if tuple((base | {(j, k): r[j] for j in range(k)})[e] for e in pairs(k + 1))
        in ww
    )


def nondominated(w):
    ps = extensions(3, w)
    m = len(ps)
    U = (1 << m) - 1
    succ = [
        sum(
            1 << j
            for j, t in enumerate(ps)
            if all(step(DIST[a], DIST[b]) for a, b in zip(s, t))
        )
        for s in ps
    ]
    unions = {0}
    for mask in set(succ):
        unions |= {q | mask for q in unions}
    candidates = {}
    for forced, r in enumerate(ps):
        if 3 not in r:
            continue
        for rest in unions:
            T = (1 << forced) | succ[forced] | rest
            S = sum(1 << j for j, o in enumerate(succ) if (T >> j) & 1 and not (o & ~T))
            pos = T & ~S
            neg = U & ~T
            if neg:
                candidates[pos, neg] = (S, T)
    keep = []
    for p, n in sorted(
        candidates, key=lambda k: (k[0].bit_count() - k[1].bit_count(), k)
    ):
        if not any(p0 & ~p == 0 and n & ~n0 == 0 for p0, n0 in keep):
            keep.append((p, n))
    return ps, [(p, n, *candidates[p, n]) for p, n in keep]


@lru_cache(None)
def coeffs():
    t = table()
    width = t.width
    columns = []
    names = []
    for j in range(width):
        e = np.zeros(width, dtype=int)
        e[j] = 1
        names.append(("mass", j))
        columns.append((e, np.zeros(width, dtype=int)))
    # A single representative of each row is enough by S4 exchangeability.
    seen = set()
    for w in finite_words(3):
        if min(permute(w, p) for p in permutations(range(3))) != w:
            continue
        spec = dict(zip(pairs(3), w))
        for i in range(3):
            a = t.event(spec | {(i, 3): 1})
            b = t.event(spec)
            key = (tuple(a), tuple(b))
            if key not in seen:
                columns.append((a, b))
                names.append(("degree", w, i))
                seen.add(key)
        ps, cuts = nondominated(w)
        ev = [t.event(spec | {(j, 3): r[j] for j in range(3)}) for r in ps]
        for pos, neg, S, T in cuts:
            a = sum(
                (v for j, v in enumerate(ev) if pos >> j & 1),
                start=np.zeros(width, dtype=int),
            )
            b = a + sum(
                (v for j, v in enumerate(ev) if neg >> j & 1),
                start=np.zeros(width, dtype=int),
            )
            key = (tuple(a), tuple(b))
            if key not in seen:
                columns.append((a, b))
                names.append(("cut", w, S, T))
                seen.add(key)
    grams = []
    for k, typ in [(1, ()), (2, (0,)), (2, (1,))]:
        ext = extensions(k, typ)
        root = dict(zip(pairs(k), typ))
        grams.append(
            np.array(
                [
                    [
                        t.event(
                            root
                            | {(i, k): s[i] for i in range(k)}
                            | {(i, k + 1): u[i] for i in range(k)}
                        )
                        for u in ext
                    ]
                    for s in ext
                ]
            )
        )
    return columns, names, grams


def model(rho, choose=None):
    t = table()
    cols, names, grams = coeffs()
    d, b = rho.denominator, rho.numerator
    ids = list(range(len(cols))) if choose is None else choose
    g = np.array(
        [
            a if names[i][0] == "mass" else d * a - b * q
            for i in ids
            for a, q in [cols[i]]
        ]
    )
    return (t.total[None, :], np.array([1]), g, grams), ids


if __name__ == "__main__":
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    cols, names, grams = coeffs()
    print(
        "finite model",
        len(table().words),
        len(cols),
        [len(z) for z in grams],
        flush=True,
    )
    for raw in [
        "0.3465",
        "0.34655",
        "0.34656",
        "0.34657",
        "0.34658",
        "0.34660",
        "0.34665",
        "0.3467",
        "0.34674",
    ]:
        rho = F(raw)
        system, ids = model(rho)
        sol = solve(system)
        print("finite", raw, sol[2], flush=True)
