"""Finite unconditional moment rows forced by the indegree CDF."""

import itertools
from fractions import Fraction as F

import numpy as np
from cdf_finite import model as base
from cdf_finite import table
from cdf_solve import solve


def margin_bound(rho, b, slots):
    origin = 1 - 2 * rho
    C = lambda t: max(F(0), 2 * rho + t - 1, rho + 2 * t - 1)
    knots = sorted(
        {origin + (b - origin) * F(j, slots) for j in range(slots + 1)}
        | ({rho} if origin < rho < b else set())
    )
    return sum((C(v) - C(u)) * (b - v) ** 2 for u, v in itertools.pairwise(knots))


def variance_row(rho, center, slots):
    t = table()
    u = t.event({(0, 1): 2})
    v = t.event({(0, 1): 2, (0, 2): 2})
    low = margin_bound(rho, center, slots)
    a = center**2 - low
    b = -2 * center
    from math import lcm

    den = lcm(a.denominator, b.denominator)
    row = np.array(
        [
            int(x) * den + int(b * den) * int(y) + int(a * den) * int(z)
            for x, y, z in zip(v, u, t.total)
        ],
        dtype=object,
    )
    return row, den, low


def summary(rho, slots):
    raw, _ids = base(rho)
    centers = [rho + F(z, 1000) for z in [-4, -2, -1, 0, 1, 2, 4]]
    rows = [variance_row(rho, k, slots)[0] for k in centers]
    normalized = np.array(
        [[float(z / max(map(abs, row))) for z in row] for row in rows]
    )
    sys = (raw[0], raw[1], np.vstack([raw[2], normalized]), raw[3])
    z = solve(sys)
    return z[2], [
        (str(k), float(y)) for k, y in zip(centers, z[3][1].dual_value[-len(centers) :])
    ]


if __name__ == "__main__":
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    for v in [
        ".34650",
        ".346515",
        ".34653",
        ".34655",
        ".34656",
        ".34658",
        ".34660",
        ".34662",
        ".34664",
        ".34665",
    ]:
        r = F(v)
        m, dual = summary(r, 12)
        print("finite CDF variance", str(r), float(m), dual, flush=True)
