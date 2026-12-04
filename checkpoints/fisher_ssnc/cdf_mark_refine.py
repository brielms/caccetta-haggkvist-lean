"""Compare four nested threshold placements and certify the best finite minimum-outdegree slice."""

import json
from fractions import Fraction as F
from pathlib import Path

from cdf_finite_marks import assemble
from cdf_solve import check_dual, exact_dual, solve
from threadpoolctl import threadpool_limits

threadpool_limits(1)


def layers(rho, fractions):
    t0 = 1 - 2 * rho
    last = F(0)
    out = []
    for f in fractions:
        t = t0 + f * (rho - t0)
        m = max(t - t0, rho + 2 * t - 1)
        out.append((t, m - last))
        last = m
    return out


def margin(rho, grid):
    s = assemble(rho, layers(rho, grid))
    return solve(s)[2]


if __name__ == "__main__":
    rho = F(".34656")
    grids = [
        (),
        (F(1, 3), F(2, 3), F(1), F(7, 3)),
        (F(1, 5), F(2, 5), F(3, 5), F(4, 5)),
        (F(1, 8), F(1, 4), F(1, 2), F(3, 4)),
        (F(1, 10), F(1, 3), F(2, 3), 1),
        (F(1, 4), F(1, 2), F(3, 4), 1),
        (F(1, 6), F(1, 2), F(5, 6), F(3, 2)),
        (F(1, 4), F(1, 2), 1, F(5, 4)),
    ]
    # Keep fixed rational fractional offsets, including for the last threshold.
    rates = []
    for grid in grids:
        z = margin(rho, grid)
        print("four-threshold scout", rho, tuple(map(str, grid)), z, flush=True)
        rates.append(z)
    best = grids[min(range(len(grids)), key=rates.__getitem__)]
    lo, hi = 346510, 346590
    while hi - lo > 1:
        mid = (lo + hi) // 2
        z = margin(F(mid, 10**6), best)
        if z >= 0:
            lo = mid
        else:
            hi = mid
    print(
        "four-threshold numerical transition",
        lo,
        hi,
        "over one million",
        tuple(map(str, best)),
        flush=True,
    )
    for b in range(hi + 0, hi + 12):
        rho = F(b, 10**6)
        strata = layers(rho, best)
        sys = assemble(rho, strata)
        val = solve(sys)
        if val[2] >= 0:
            continue
        try:
            dat = exact_dual(sys, val)
            v = check_dual(sys, dat)
            dat.update(rho=str(rho), strata=[[str(t), str(m)] for t, m in strata])
            Path("cdf_finite_marks_best.json").write_text(json.dumps(dat))
            print("BEST FOUR CDF EXACT", str(rho), str(v), flush=True)
            break
        except (AssertionError, ValueError):
            pass
