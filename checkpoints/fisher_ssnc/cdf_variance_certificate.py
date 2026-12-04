"""Exact finite four-vertex certificate including an OAI indegree CDF moment."""

import json
from fractions import Fraction as F
from math import lcm
from pathlib import Path

import numpy as np
from cdf_finite import coeffs, model, table
from cdf_solve import solve
from cdf_variance import margin_bound


def cdf_row(rho, center, slots):
    t = table()
    lower = margin_bound(rho, center, slots)
    lower = F((lower * 10**11).__floor__(), 10**11)
    d = lcm((center**2 - lower).denominator, (2 * center).denominator)
    row = (
        int(d) * t.event({(0, 1): 2, (0, 2): 2}).astype(object)
        - int(2 * center * d) * t.event({(0, 1): 2}).astype(object)
        + int((center**2 - lower) * d) * t.total.astype(object)
    )
    return row, lower


def exact_max(data):
    rho, center = F(data["rho"]), F(data["center"])
    row, lower = cdf_row(rho, center, data["intervals"])
    assert lower == F(data["moment_lower"]) and int(data["cdf_weight"]) >= 0
    cols, names, grams = coeffs()
    sums = int(data["cdf_weight"]) * row
    for i, j in data["weights"]:
        assert names[i][0] != "mass" and int(j) >= 0
        a, b = cols[i]
        sums += int(j) * (rho.denominator * a - rho.numerator * b).astype(object)
    for g, L in zip(grams, data["factors"], strict=True):
        f = np.array(L, dtype=object)
        sums += (f.T @ f).reshape(-1) @ g.reshape(len(g) ** 2, -1)
    return max(F(int(x), int(u)) for x, u in zip(sums, table().total))


def make(rho, center, slots):
    t = table()
    row, lower = cdf_row(rho, center, slots)
    r = np.array(row, dtype=float)
    scale = max(np.abs(r))
    orig, _ = model(rho)

    def with_ids(ids):
        sys, _ = model(rho, ids)
        return (sys[0], sys[1], np.vstack([sys[2], r / scale]), sys[3])

    all_ids = list(range(len(orig[2])))

    def unpack(ids):
        sys = with_ids(ids)
        ans = solve(sys)
        dual = np.zeros(len(sys[2]))
        dual[ans[4]] = ans[3][1].dual_value
        return sys, ans, dual

    sys, ans, dual = unpack(all_ids)
    print("variance trial", str(rho), float(ans[2]), flush=True)
    if ans[2] >= 0:
        return
    for eps in (1e-4, 1e-6, 0):
        ids = [i for i in all_ids if i < t.width or dual[i] > eps]
        sys, ans, d = unpack(ids)
        if ans[2] >= 0:
            continue
        n = 10**14
        assert d[-1] > 0
        weights = [
            [i, str(round(float(d[j]) / np.linalg.norm(sys[2][j]) * n * n))]
            for j, i in enumerate(ids)
            if i >= t.width and d[j] > 0
        ]
        factors = []
        for block, c in zip(sys[3], ans[3][2:]):
            z = c.dual_value / max(
                np.linalg.norm(block.reshape(len(block) ** 2, -1), axis=1)
            )
            vals, vecs = np.linalg.eigh((z + z.T) / 2)
            keep = vals > 1e-13
            factors.append(
                np.rint((vecs[:, keep] * np.sqrt(vals[keep])).T * n)
                .astype(np.int64)
                .tolist()
            )
        data = {
            "rho": str(rho),
            "center": str(center),
            "intervals": slots,
            "moment_lower": str(lower),
            "cdf_weight": str(round(float(d[-1]) / np.linalg.norm(r) * n * n)),
            "weights": weights,
            "factors": factors,
        }
        upper = exact_max(data)
        if upper < 0:
            print(
                "EXACT VARIANCE",
                str(rho),
                str(lower),
                str(upper),
                len(weights),
                flush=True,
            )
            return data


if __name__ == "__main__":
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    path = Path("cdf_variance_data.json")
    for slots, thresholds in [
        (64, [".34664", ".346636", ".346634", ".346632", ".346630"]),
        (256, [".34663", ".346628", ".346626", ".346624", ".346622"]),
    ]:
        for val in thresholds:
            data = make(F(val), F("0.3475"), slots)
            if data is None:
                break
            path.write_text(json.dumps(data))
    print("variance certificate completed", flush=True)
