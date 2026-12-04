"""Uniform minimum-degree test for the fission limit. The four thresholds are held fixed for each exclusion."""

import gzip
import json
from fractions import Fraction as F
from math import lcm

import numpy as np
from cdf_solve import check_dual, exact_dual, solve
from cdf_universal import cap_rows, pairs, patterns, tables
from endpoint_bonus import strata, terms
from flag_support_model import local_blocks
from weighted_flag_tables import canonical


def system(rho, mode="safe"):
    p, h = tables()
    layers = strata(rho)
    d, b = rho.denominator, rho.numerator
    eye = np.eye(p.width + len(layers) * h.width, dtype=np.int64)
    P = eye[: p.width]
    scale = lcm(*(m.denominator for _, m in layers))
    R = scale * P[[p.index[canonical(4, w)] for w in h.words]]
    forms = [(p, P, None)]
    eq = [p.total @ P]
    rhs = [1]
    lin = []
    gram = []
    for i, (tau, m) in enumerate(layers):
        H = eye[p.width + i * h.width : p.width + (i + 1) * h.width]
        R = R - int(m * scale) * H
        forms.append((h, H, tau))
        eq.append(h.total @ H)
        rhs.append(1)
        for w in patterns(3):
            base = dict(zip(pairs(3), w))
            eq.append(
                h.event({(i + 1, j + 1): r for (i, j), r in base.items()}) @ H
                - p.event(base) @ P
            )
            rhs.append(0)
    forms.append((h, R, None))
    for t, T, tau in forms:
        lin.extend(T)
        for w in patterns(3):
            base = dict(zip(pairs(3), w))
            for j in range(3):
                lin.append((d * t.event(base | {(j, 3): 1}) - b * t.event(base)) @ T)
        for a, comp, root, k in terms(t is h)[0]:
            lin.append((d * a - b * comp) @ T)
            if k <= 2 or mode == "all":
                lin.append((3 * d * a - d * comp + (d - 3 * b) * root) @ T)
        gram.extend(
            v @ T
            for v in local_blocks(t, (0, 1, 2) if t is h else (0, 1), rho, full=True)
        )
        dmat = np.array(
            [
                [
                    d * t.event({(0, 1): i, (0, 2): j, (0, 3): 1})
                    - b * t.event({(0, 1): i, (0, 2): j})
                    for j in range(3)
                ]
                for i in range(3)
            ]
        )
        gram.append(dmat @ T)
        if tau is not None:
            z, blk = cap_rows(tau, rho, True)
            lin.extend(z @ T)
            gram.append(blk @ T)
    g = np.unique(lin, axis=0)
    return np.array(eq), np.array(rhs), g[g.any(axis=1)], gram


def rational(system, result):
    import sympy as sp
    from cdf_primal import check, fix, projection

    a, b, _, _ = system
    v = sp.Matrix([sp.Rational(round(float(i) * 10**17), 10**17) for i in result[1]])
    v = fix(v, b, projection(a))
    den = lcm(*(int(x.q) for x in v))
    out = {"den": str(den), "v": [str(int(x * den)) for x in v]}
    check(system, out)
    return out


if __name__ == "__main__":
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    rec = {}

    def trial(n):
        rho = F(n, 10**6)
        sy = system(rho)
        res = solve(sy)
        if res[2] > 0:
            z = rational(sy, res)
            tag = "feasible"
        else:
            z = exact_dual(sy, res)
            check_dual(sy, z)
            tag = "infeasible"
        rec[tag] = dict(z, rho=str(rho), mode="safe", status=tag)
        with gzip.open("bonus_minimum.json.gz", "wt") as f:
            json.dump(rec, f, separators=(",", ":"))
        print("uniform exact", n, tag, flush=True)
        return tag

    lo, hi = 345700, 346496
    for n in [345983, 345984, 346300, 346496]:
        if trial(n) == "infeasible":
            hi = min(hi, n)
        else:
            lo = max(lo, n)
    while hi - lo > 1:
        j = (lo + hi) // 2
        if trial(j) == "feasible":
            lo = j
        else:
            hi = j
    print("uniform bracket", lo, hi, flush=True)
