"""Generate rational nested witnesses for the requested thresholds and the whole CDF."""

import itertools
import json
from fractions import Fraction as F
from pathlib import Path

from cdf_primal import check, recover
from cdf_solve import solve
from cdf_universal import assemble, cdf_layers
from threadpoolctl import threadpool_limits


def generate(rho, strata, tail, path):
    system = assemble(rho, strata, tail_tau=tail)
    _, vector, margin, _, _ = solve(system)
    if margin <= 0:
        raise ValueError(f"no strictly feasible numerical point for {rho}")
    data = recover(rho, vector)
    check(system, data)
    data.update(
        rho=str(rho),
        strata=[[str(t), str(m)] for t, m in strata],
        tail=str(tail) if tail is not None else None,
    )
    path.write_text(json.dumps(data))


def grids(rho):
    low = 1 - 2 * rho
    cdf = lambda s: max(F(0), 2 * rho + s - 1, rho + 2 * s - 1)
    fixed = cdf_layers(rho, [low, rho, F(2, 5), F(9, 20), F(1, 2)], F(1, 1000))
    yield "requested", fixed, None
    # Quantize an eight-bin grid more finely near the lowest possible indegree.
    pts = [low] + [
        low + (rho - low) * F(round(100000 * (1 - (1 - i / 8) ** (2 / 3))), 100000)
        for i in range(1, 8)
    ]
    pts.extend([rho, F(".358"), F(".38")])
    yield (
        "continuum",
        [(t, cdf(u) - cdf(t)) for t, u in itertools.pairwise(pts)],
        pts[-1],
    )


if __name__ == "__main__":
    with threadpool_limits(1):
        for rho in (F(693, 2000), F(34651, 100000)):
            for label, strata, tail in grids(rho):
                generate(rho, strata, tail, Path(f"cdf_{label}_{rho.numerator}.json"))
