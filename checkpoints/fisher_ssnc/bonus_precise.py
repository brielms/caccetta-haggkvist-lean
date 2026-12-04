"""Refit an exact separator on the active scalar rows using SDPA-GMP."""

import gzip
import json
from fractions import Fraction as F
from math import ceil, sqrt

import numpy as np
from bonus_minimum import rational, system
from cdf_primal import check, recover
from cdf_solve import check_dual, exact_dual, solve
from endpoint_bonus import build
from threadpoolctl import threadpool_limits


def solve_precise(r, mode):
    sy = system(r) if mode == "safe" else build(r, mode)
    start = solve(sy)
    a, b, g, bs = sy

    def finish(ans, sy2, indices):
        if ans[2] > 0:
            z = rational(sy, ans) if mode == "safe" else recover(r, ans[1], 10**18)
            check(sy, z)
            return z, "feasible"
        z = exact_dual(sy2, ans)
        check_dual(sy2, z)
        ws = ["0"] * len(g)
        for i, w in zip(indices, z["weights"]):
            ws[i] = w
        z["weights"] = ws
        check_dual(sy, z)
        return z, "infeasible"

    try:
        return finish(start, sy, range(len(g)))
    except (ValueError, AssertionError):
        pass
    x = start[1]
    norm = np.linalg.norm(g, axis=1)
    slack = (g @ x) / norm
    dual = np.zeros(len(g))
    dual[start[4]] = start[3][1].dual_value
    active = np.union1d(np.argsort(slack)[:280], np.flatnonzero(dual > 1e-7))
    # Every ordinary and marked law has fixed mass. Keeping its coordinate
    # lower bounds makes every reduced auxiliary problem bounded in the laws.
    coordinates = (np.count_nonzero(g, axis=1) == 1) & (g.max(axis=1) > 0)
    active = np.union1d(active, np.flatnonzero(coordinates))
    for _ in range(3):
        sy2 = a, b, g[active], bs
        ans = solve(sy2, "SDPA")
        try:
            return finish(ans, sy2, active)
        except (ValueError, AssertionError) as e:
            print("retry", mode, r, ans[2], str(e)[:90], flush=True)
        slack = g @ ans[1] / norm
        missing = np.setdiff1d(np.flatnonzero(slack < max(ans[2], 0)), active)
        active = np.union1d(active, missing[np.argsort(slack[missing])[:450]])
    raise ValueError("interval precision exhausted")


if __name__ == "__main__":
    threadpool_limits(1)
    for mode in ["safe", "all"]:
        lo, hi = F(345983, 10**6), F(345984, 10**6)
        rec = {}
        for it in range(15):
            r = ((lo + hi) / 2).limit_denominator(
                min(1000000, ceil(5 / sqrt(float(hi - lo))))
            )
            if not lo < r < hi:
                break
            try:
                z, tag = solve_precise(r, mode)
            except (AssertionError, ValueError, ArithmeticError) as e:
                print(
                    "multiprecision stopped",
                    mode,
                    r,
                    type(e).__name__,
                    str(e)[:200],
                    flush=True,
                )
                break
            if tag == "feasible":
                lo = r
            else:
                hi = r
            rec[tag] = dict(z, rho=str(r), mode=mode, status=tag)
            with gzip.open("bonus_precise_" + mode + ".json.gz", "wt") as f:
                json.dump(rec, f, separators=(",", ":"))
            print(
                "multiprecision bracket",
                mode,
                str(lo),
                str(hi),
                format(float(lo), ".12f"),
                format(float(hi), ".12f"),
                flush=True,
            )
