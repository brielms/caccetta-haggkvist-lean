"""Find rational primal and dual bracketing witnesses on the original marked slice."""

import json
from fractions import Fraction as F
from pathlib import Path

from cdf_primal import check, recover
from cdf_solve import check_dual, exact_dual, solve
from flag_support_model import assemble
from threadpoolctl import threadpool_limits


def bracket(rho, seed):

    def certify(k):
        share = F(k, 10**8)
        system = assemble(rho, share)
        sol = solve(system)
        for way in [1, -1] if sol[2] > 0 else [-1, 1]:
            try:
                if way == 1:
                    dat = recover(rho, sol[1])
                    check(system, dat)
                else:
                    dat = exact_dual(system, sol)
                    check_dual(system, dat)
                dat.update(rho=str(rho), share=str(share), direction=way)
                return way, dat
            except (AssertionError, ValueError, ZeroDivisionError):
                pass
        return 0, None

    lo, hi = seed - 1200, seed + 1200
    assert certify(lo)[0] == 1 and certify(hi)[0] == -1
    lower = certify(lo)[1]
    upper = certify(hi)[1]
    unknown = set()
    for _ in range(38):
        trials = [k for k in range(lo + 1, hi) if k not in unknown]
        if not trials:
            break
        mid = min(trials, key=lambda k: abs(k - (lo + hi) / 2))
        way, dat = certify(mid)
        if way == 1:
            lo = mid
            lower = dat
        elif way == -1:
            hi = mid
            upper = dat
        else:
            unknown.add(mid)
        if hi - lo <= 1:
            break
    print("EXACT BRACKET", str(rho), lo, hi, "over 100000000", flush=True)
    Path("cdf_bracket_" + str(rho.numerator) + ".json").write_text(
        json.dumps({"lower": lower, "upper": upper})
    )


if __name__ == "__main__":
    with threadpool_limits(1):
        for rho, seed in [(F(693, 2000), 1909220), (F(34651, 100000), 1772440)]:
            bracket(rho, seed)
