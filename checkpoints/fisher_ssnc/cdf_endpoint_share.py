"""Minimum-outdegree marked test supplied by fission of a minimal coefficient-three endpoint."""

import json
from fractions import Fraction as F
from pathlib import Path

from cdf_finite_marks import assemble
from cdf_solve import check_dual, exact_dual, solve


def system(rho):
    return assemble(rho, [(1 - 2 * rho, (3 * rho - 1) / 2)])


if __name__ == "__main__":
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    lo, hi = 346200, 346500
    while hi - lo > 1:
        mid = (lo + hi) // 2
        val = solve(system(F(mid, 10**6)))[2]
        print("endpoint share probe", mid, val, flush=True)
        if val >= 0:
            lo = mid
        else:
            hi = mid
    for b in range(hi, hi + 12):
        rho = F(b, 10**6)
        sys = system(rho)
        result = solve(sys)
        if result[2] >= 0:
            continue
        try:
            data = exact_dual(sys, result)
            upper = check_dual(sys, data)
            data.update(rho=str(rho), marked_share=str((3 * rho - 1) / 2))
            Path("cdf_endpoint_share.json").write_text(
                json.dumps(data, separators=(",", ":"))
            )
            print(
                "EXACT MINIMAL ENDPOINT",
                str(rho),
                data["marked_share"],
                str(upper),
                flush=True,
            )
            break
        except (AssertionError, ValueError):
            pass
