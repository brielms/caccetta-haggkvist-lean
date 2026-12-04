"""All one-step expansion cuts on one to three roots; indegree CDF flags at order four."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product

import numpy as np
from flag_support_model import Marked, local_blocks
from weighted_flag_tables import Tables, canonical, pairs, patterns


def step(a, b):
    return (b[0] == 1 if a[0] == 0 else b[0] <= a[0] + 1) and (
        a[1] == 1 if b[1] == 0 else a[1] <= b[1] + 1
    )


def coarse(p):
    if p == (0, 0):
        return p
    if p[0] == 1:
        return (1, 3)
    if p[1] == 1:
        return (3, 1)
    return (2, 2)


def distance_audit(cap):
    types = [(0, 0)] + [
        (i, j) for i, j in product(range(1, cap + 1), repeat=2) if i + j >= 4
    ]
    image = set(map(coarse, types))
    assert len(image) == 4 and all(
        not step(a, b) or step(coarse(a), coarse(b))
        for a, b in product(types, repeat=2)
    )
    assert all(
        step(a, b) == step(coarse(a), coarse(b)) for a, b in product(image, repeat=2)
    )

    def consistent(seq):
        d = {}
        for (u, v), p in zip(pairs(3), seq):
            d[u, v], d[v, u] = p
        return all(d[i, j] <= d[i, k] + d[k, j] for i, j, k in permutations(range(3)))

    valid = [w for w in product(types[1:], repeat=3) if consistent(w)]
    assert all(consistent(tuple(map(coarse, w))) for w in valid)
    lifted = {tuple(map(coarse, w)) for w in valid}
    assert len(lifted) == len(patterns(3)) and all(w in valid for w in lifted)
    return {
        "distance_cap": cap,
        "distinct_pair_types": len(types) - 1,
        "valid_ordered_distinct_root_triples": len(valid),
        "coarse_root_types": len(lifted),
        "checked_step_implications": len(types) ** 2,
    }


@lru_cache(None)
def profile_cuts(k, word):
    spec = dict(zip(pairs(k), word))
    profs = []
    for rel in product(range(3), repeat=k):
        w = tuple((spec | {(j, k): rel[j] for j in range(k)})[e] for e in pairs(k + 1))
        if w in patterns(k + 1):
            profs.append(rel)
    # On the distance face (1,3), (3,1), (2,2), a step s->t is forbidden
    # exactly when some tagged root points to s and is reached from t.
    successors = [
        sum(
            1 << j
            for j, t in enumerate(profs)
            if not any(a == 1 and b == 2 for a, b in zip(s, t))
        )
        for s in profs
    ]
    universe = (1 << len(profs)) - 1
    unions = {0}
    for mask in set(successors):
        unions.update({s | mask for s in unions})
    candidates = set()
    for i in range(k):
        forced = sum(1 << j for j, t in enumerate(profs) if t[i] == 1)
        for added in unions:
            target = forced | added
            # For this target the lowest-cost set includes each available
            # source inside it whose entire successor set was already paid.
            inside = sum(
                1 << j
                for j, o in enumerate(successors)
                if target >> j & 1 and o & ~target == 0
            )
            positive = target & ~inside
            negative = universe & ~target
            if negative:
                candidates.add((positive, negative))
    # Domination is independent of 0<rho<1. An included negative or a
    # removed positive makes a row stronger on nonnegative profile masses.
    keep = []
    for p, n in sorted(
        candidates, key=lambda e: (e[0].bit_count() - e[1].bit_count(), e)
    ):
        if not any((p0 & ~p) == 0 and (n & ~n0) == 0 for p0, n0 in keep):
            keep.append((p, n))
    return profs, keep, len(candidates)


@lru_cache(None)
def tables():
    return Tables(4), Marked()


@lru_cache(None)
def cut_coefficients(marked):
    table = tables()[int(marked)]
    cuts = set()
    for k in range(1, 4):
        for w in patterns(k):
            profs, rows, _ = profile_cuts(k, w)
            base = dict(zip(pairs(k), w))
            ev = [table.event(base | {(j, k): r[j] for j in range(k)}) for r in profs]
            for pos, neg in rows:
                a = sum(
                    (v for j, v in enumerate(ev) if pos >> j & 1),
                    start=np.zeros(table.width, dtype=np.int64),
                )
                b = sum(
                    (v for j, v in enumerate(ev) if neg >> j & 1),
                    start=np.zeros(table.width, dtype=np.int64),
                )
                cuts.add((tuple(a), tuple(a + b)))
    sorted_cuts = sorted(cuts)
    return tuple(np.array(a, dtype=np.int64) for a in zip(*sorted_cuts))


@lru_cache(None)
def cap_rows(tau, rho, full=False):
    t = tables()[1]
    d, b = tau.denominator, tau.numerator
    rows = []
    for w in patterns(3):
        spec = dict(zip(pairs(3), w))
        rows.append(b * t.event(spec) - d * t.event(spec | {(0, 3): 2}))
    # Rooted localizer for tau-d^-. For the exact-out model the outgoing
    # flag is eliminated by the outdegree equalities.
    states = [0, 1, 2] if full else [0, 2]
    mat = np.array(
        [
            [
                b * t.event({(0, 1): i, (0, 2): j})
                - d * t.event({(0, 1): i, (0, 2): j, (0, 3): 2})
                for j in states
            ]
            for i in states
        ]
    )
    return np.array(rows), mat


def assemble(rho, strata, universal=True, tail_tau=None, full=False):
    """strata = (threshold, fixed incremental mass); remaining roots are unrestricted."""
    p, h = tables()
    d, b = rho.denominator, rho.numerator
    width = p.width + len(strata) * h.width
    lifted = np.array([p.index[canonical(4, w)] for w in h.words])
    unit = np.eye(width, dtype=np.int64)
    to_p = unit[: p.width]
    forms = [(p, to_p, None)]
    import math

    scale = math.lcm(*(mass.denominator for tau, mass in strata))
    rem = scale * to_p[lifted]
    for i, (tau, mass) in enumerate(strata):
        H = unit[p.width + i * h.width : p.width + (i + 1) * h.width]
        forms.append((h, H, tau))
        rem = rem - int(scale * mass) * H
    if strata:
        assert sum(mass for _, mass in strata) < 1 and all(
            mass > 0 for _, mass in strata
        )
        forms.append((h, rem, tail_tau))
    eqs = []
    rhs = []
    ine = []
    blocks = []

    def eq(a, b=0):
        eqs.append(a)
        rhs.append(b)

    for j, (t, T, tau) in enumerate(forms):
        eqroot = j <= len(strata)
        if eqroot:
            eq(t.total @ T, 1)
            for w in patterns(3):
                spec = dict(zip(pairs(3), w))
                for i in range(3):
                    eq((d * t.event(spec | {(i, 3): 1}) - b * t.event(spec)) @ T)
            if j:
                for w in patterns(3):
                    spec = dict(zip(pairs(3), w))
                    eq(
                        h.event({(i + 1, j + 1): a for (i, j), a in spec.items()}) @ T
                        - p.event(spec) @ to_p
                    )
                for i, jj in product(range(3), repeat=2):
                    m = d - 2 * b if jj == 0 else b
                    eq(
                        (
                            d * h.event({(0, 1): i, (2, 3): jj})
                            - m * h.event({(0, 1): i})
                        )
                        @ T
                    )
        ine.extend(T)
        for block in local_blocks(t, (0, 1) if j == 0 else (0, 1, 2), rho, full=full):
            blocks.append(block @ T)
        if tau is not None:
            rows, cap = cap_rows(tau, rho, full)
            ine.extend(rows @ T)
            blocks.append(cap @ T)
        if universal:
            cp, cm = cut_coefficients(j != 0)
            ine.extend((d * cp - b * cm) @ T)
    a = np.array(eqs)
    g = np.unique(ine, axis=0)
    return a, np.array(rhs), g[np.any(g, axis=1)], blocks


def cdf_layers(rho, thresholds, first):
    previous = F(0)
    result = []
    for j, tau in enumerate(thresholds):
        bound = max(F(0), 2 * rho + tau - 1, rho + 2 * tau - 1)
        cumulative = max(bound, first if j == 0 else previous)
        if cumulative > previous:
            result.append((tau, cumulative - previous))
            previous = cumulative
    return result
