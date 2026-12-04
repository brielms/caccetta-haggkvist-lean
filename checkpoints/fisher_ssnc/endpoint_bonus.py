"""Coefficient-three cut audit and marked four-vertex endpoint slices."""

import gzip
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

import numpy as np
from cdf_primal import check, recover
from cdf_solve import check_dual, exact_dual, solve
from cdf_universal import assemble as ordinary
from cdf_universal import cdf_layers, pairs, patterns, profile_cuts, tables


@lru_cache(None)
def terms(mark):
    tab = tables()[int(mark)]
    data = {}
    stats = {}
    for k in range(1, 4):
        for w in patterns(k):
            prof, rows, _ = profile_cuts(k, w)
            root = dict(zip(pairs(k), w))
            events = [
                tab.event(root | {(j, k): v for j, v in enumerate(r)}) for r in prof
            ]
            for pos, neg in rows:
                source = [r for j, r in enumerate(prof) if not ((pos | neg) >> j) & 1]
                cover = next(
                    (
                        len(ix)
                        for l in range(k + 1)
                        for ix in combinations(range(k), l)
                        if all(any(r[i] == 1 for i in ix) for r in source)
                    ),
                    99,
                )
                a = sum(
                    (v for j, v in enumerate(events) if pos >> j & 1),
                    np.zeros(tab.width, dtype=int),
                )
                b = sum(
                    (v for j, v in enumerate(events) if ((pos | neg) >> j) & 1),
                    np.zeros(tab.width, dtype=int),
                )
                c = tab.event(root)
                key = tuple(a), tuple(b), tuple(c)
                data[key] = min(cover, data.get(key, 99))
                stats[k, cover] = 1 + stats.get((k, cover), 0)
    return [
        (np.array(a), np.array(b), np.array(c), lim)
        for (a, b, c), lim in sorted(data.items())
    ], stats


def strata(rho):
    delta = 3 * rho - 1
    return cdf_layers(
        rho, [1 - 2 * rho, 1 - 2 * rho + 3 * delta / 4, rho, F(2, 5)], delta / 2
    )


def build(rho, mode, layers=None):
    from math import lcm

    from weighted_flag_tables import canonical

    if layers is None:
        layers = strata(rho)
    a, b, g, blocks = ordinary(rho, layers)
    p, h = tables()
    basis = np.eye(a.shape[1], dtype=np.int64)
    P = basis[: p.width]
    lifted = [p.index[canonical(4, w)] for w in h.words]
    den = lcm(*(m.denominator for _, m in layers))
    R = den * P[lifted]
    forms = [(False, P)]
    for j, (_, m) in enumerate(layers):
        H = basis[p.width + j * h.width : p.width + (j + 1) * h.width]
        R = R - int(m * den) * H
        forms.append((True, H))
    forms.append((True, R))
    extra = []
    n, d = rho.numerator, rho.denominator
    for mark, T in forms:
        rows, _ = terms(mark)
        for left, uncovered, root, cover in rows:
            if mode == "all" or cover <= 2:
                # a = boundary mass, uncovered = mass outside the source.
                # 3*a + source >= 3*rho*root, with source = root - uncovered.
                extra.append((3 * d * left - d * uncovered + (d - 3 * n) * root) @ T)
    gg = np.unique(np.vstack([g, *extra]), axis=0)
    return a, b, gg, blocks


def test(rho, mode):
    sys = build(rho, mode)
    ans = solve(sys)
    if ans[2] > 0:
        d = recover(rho, ans[1])
        check(sys, d)
        tag = "feasible"
    else:
        d = exact_dual(sys, ans)
        check_dual(sys, d)
        tag = "infeasible"
    d.update(rho=str(rho), mode=mode, status=tag)
    return d


if __name__ == "__main__":
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    for mark in (False, True):
        rows, stats = terms(mark)
        print(
            "bonus masks",
            mark,
            len(rows),
            {c: sum(z[3] == c for z in rows) for c in range(4)},
            stats,
            flush=True,
        )
    for mode in ["safe", "all"]:
        a, b = 333334, 346496
        rec = {}
        for target in [334000, 340000, 346496]:
            try:
                r = test(F(target, 10**6), mode)
                rec[r["status"]] = r
                if r["status"] == "feasible":
                    a = max(a, target)
                else:
                    b = min(b, target)
                print("exact", mode, target, r["status"], flush=True)
            except (AssertionError, ValueError) as ex:
                print("no certificate", target, ex, flush=True)
        while b - a > 1:
            k = (a + b) // 2
            try:
                r = test(F(k, 10**6), mode)
            except (AssertionError, ValueError) as ex:
                print("uncertain", k, ex, flush=True)
                break
            rec[r["status"]] = r
            if r["status"] == "feasible":
                a = k
            else:
                b = k
        with gzip.open("bonus_" + mode + ".json.gz", "wt") as f:
            json.dump(rec, f, separators=(",", ":"))
        print("RESULT", mode, a, b, "over one million", flush=True)
