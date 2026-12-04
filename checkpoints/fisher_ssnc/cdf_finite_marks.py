"""Finite marked-root relaxation with minimum outdegree, the indegree CDF, and root collisions."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import lcm

import numpy as np
from cdf_finite import Finite, extensions, finite_words, nondominated, permute, table
from cdf_solve import solve
from weighted_flag_tables import pairs


@lru_cache(None)
def root_table():
    t = Finite.__new__(Finite)
    lab = finite_words(4)
    perms = [(0,) + v for v in permutations((1, 2, 3))]
    canon = [min(permute(w, p) for p in perms) for w in lab]
    t.words = sorted(set(canon))
    idx = {w: i for i, w in enumerate(t.words)}
    t.ids = np.array([idx[w] for w in canon])
    t.width = len(idx)
    t.lab = np.array(lab)
    t.total = t.event({})
    return t


@lru_cache(None)
def features(mark):
    t = root_table() if mark else table()
    rows = set()
    caps = set()
    for w in finite_words(3):
        root = dict(zip(pairs(3), w))
        ps, cuts = nondominated(w)
        ev = [t.event(root | {(j, 3): r[j] for j in range(3)}) for r in ps]
        for j in range(3):
            rows.add((tuple(t.event(root | {(j, 3): 1})), tuple(t.event(root))))
        for pos, neg, _, _ in cuts:
            a = sum(
                (v for j, v in enumerate(ev) if pos >> j & 1),
                np.zeros(t.width, dtype=int),
            )
            b = a + sum(
                (v for j, v in enumerate(ev) if neg >> j & 1),
                np.zeros(t.width, dtype=int),
            )
            rows.add((tuple(a), tuple(b)))
        caps.add((tuple(t.event(root)), tuple(t.event(root | {(0, 3): 2}))))
    grams = []
    for k, w in [(1, ())] + [(2, (z,)) for z in ([0, 1, 2, 3] if mark else [0, 1, 3])]:
        ps = extensions(k, w)
        root = dict(zip(pairs(k), w))
        grams.append(
            np.array(
                [
                    [
                        t.event(
                            root
                            | {(j, k): x[j] for j in range(k)}
                            | {(j, k + 1): y[j] for j in range(k)}
                        )
                        for y in ps
                    ]
                    for x in ps
                ]
            )
        )
    conditions = []
    for d in (1, 2):
        f0 = np.array(
            [[t.event({(0, 1): i, (0, 2): j}) for j in range(4)] for i in range(4)]
        )
        f1 = np.array(
            [
                [t.event({(0, 1): i, (0, 2): j, (0, 3): d}) for j in range(4)]
                for i in range(4)
            ]
        )
        conditions.append((f0, f1))
    return np.array(sorted(rows)), np.array(sorted(caps)), grams, conditions


def assemble(rho, strata):
    p, h = table(), root_table()
    idx = {w: i for i, w in enumerate(p.words)}
    lifted = [
        idx[min(permute(w, perm) for perm in permutations(range(4)))] for w in h.words
    ]
    unit = np.eye(p.width + len(strata) * h.width, dtype=int)
    P = unit[: p.width]
    scale = lcm(*(mass.denominator for _, mass in strata)) if strata else 1
    R = scale * P[lifted]
    forms = [(p, P, None)]
    a = [p.total @ P]
    b = [1]
    ineq = []
    blocks = []
    for j, (tau, mass) in enumerate(strata):
        H = unit[p.width + j * h.width : p.width + (j + 1) * h.width]
        forms.append((h, H, tau))
        R = R - int(mass * scale) * H
        a.append(h.total @ H)
        b.append(1)
        for w in finite_words(3):
            root = dict(zip(pairs(3), w))
            a.append(
                h.event({(i + 1, j + 1): r for (i, j), r in root.items()}) @ H
                - p.event(root) @ P
            )
            b.append(0)
    if strata:
        forms.append((h, R, None))
    for t, T, tau in forms:
        rows, caps, grams, cond = features(t is h)
        ineq.extend(T)
        ineq.extend((rho.denominator * rows[:, 0] - rho.numerator * rows[:, 1]) @ T)
        blocks.extend(g @ T for g in grams)
        blocks.append((rho.denominator * cond[0][1] - rho.numerator * cond[0][0]) @ T)
        if tau is not None:
            ineq.extend((tau.numerator * caps[:, 0] - tau.denominator * caps[:, 1]) @ T)
            blocks.append(
                (tau.numerator * cond[1][0] - tau.denominator * cond[1][1]) @ T
            )
    g = np.unique(ineq, axis=0)
    return np.array(a), np.array(b), g[np.any(g, axis=1)], blocks


def thresholds(rho):
    low = 1 - 2 * rho
    out = []
    last = F(0)
    for t in [low + (rho - low) / 3, low + 2 * (rho - low) / 3, rho, F(2, 5)]:
        mass = max(2 * rho + t - 1, rho + 2 * t - 1, F(0))
        out.append((t, mass - last))
        last = mass
    return out


if __name__ == "__main__":
    import json
    import time
    from pathlib import Path

    from cdf_solve import check_dual, exact_dual
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    for value in [
        ".34662",
        ".34660",
        ".34658",
        ".34656",
        ".34654",
        ".34652",
        ".34651",
        ".34650",
    ]:
        rho = F(value)
        start = time.monotonic()
        layers = thresholds(rho)
        system = assemble(rho, layers)
        sol = solve(system)
        print(
            "finite marked slice",
            str(rho),
            system[0].shape,
            system[2].shape,
            sol[2],
            round(time.monotonic() - start, 2),
            flush=True,
        )
        if sol[2] >= 0:
            break
        try:
            data = exact_dual(system, sol)
            rhs = check_dual(system, data)
            data.update(rho=str(rho), strata=[[str(t), str(z)] for t, z in layers])
            Path("cdf_finite_marks_" + str(rho.numerator) + ".json").write_text(
                json.dumps(data)
            )
            print("EXACT MINIMUM-OUT CDF", str(rho), str(rhs), flush=True)
        except (AssertionError, ValueError) as e:
            print("fractional dual did not separate", e, flush=True)
