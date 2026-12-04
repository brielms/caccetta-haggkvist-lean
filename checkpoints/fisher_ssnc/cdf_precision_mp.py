"""Refine the marked-share brackets using an SDPA-GMP discovery step."""

import json
from fractions import Fraction as F
from pathlib import Path

from cdf_primal import check, recover
from cdf_solve import check_dual, exact_dual, solve
from flag_support_model import assemble
from threadpoolctl import threadpool_limits


def test(rho, k, den):
    system = assemble(rho, F(k, den))
    val = solve(system, solver="SDPA")
    print("GMP slice", str(rho), k, float(val[2]), flush=True)
    try:
        if val[2] > 0:
            data = recover(rho, val[1], precision=10**18)
            check(system, data)
            direction = 1
        else:
            data = exact_dual(system, val)
            check_dual(system, data)
            direction = -1
    except (AssertionError, ValueError, ZeroDivisionError):
        return 0, None
    data.update(rho=str(rho), share=str(F(k, den)), direction=direction)
    return direction, data


if __name__ == "__main__":
    import time

    threadpool_limits(1)
    for rho in [F(693, 2000), F(34651, 100000)]:
        path = Path(f"cdf_bracket_{rho.numerator}.json")
        proof = json.loads(path.read_text())
        den = 10**12
        lo = int(F(proof["lower"]["share"]) * den)
        hi = int(F(proof["upper"]["share"]) * den)
        for j in range(18):
            if hi - lo <= 1:
                break
            k = (lo + hi) // 2
            time0 = time.monotonic()
            sign, data = test(rho, k, den)
            print(
                "GMP validation", sign, round(time.monotonic() - time0, 2), flush=True
            )
            if sign == 0:
                break
            if sign == 1:
                lo = k
                proof["lower"] = data
            else:
                hi = k
                proof["upper"] = data
            path.write_text(json.dumps(proof))
        print("GMP bracket", rho, lo, hi, den, flush=True)
