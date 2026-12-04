"""Find integer SOS and cut weights for the finite three-root distance verifier."""

import json
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from cdf_finite import coeffs, model, table
from cdf_solve import solve


def certificate(rho):
    full, ids = model(rho)
    _col, names, _grams = coeffs()
    sol = solve(full)
    v = sol[2]
    if v >= 0:
        return None
    density = np.zeros(len(ids))
    density[sol[4]] = sol[3][1].dual_value
    for eps in [1e-3, 1e-5, 1e-7, 0]:
        choose = [i for i, k in enumerate(names) if k[0] == "mass" or density[i] > eps]
        sys, ids = model(rho, choose)
        _ix, _x, gap, cons, keep = solve(sys)
        if gap >= 0:
            continue
        n = 10**10
        ints = [0] * len(choose)
        for j, y in zip(keep, cons[1].dual_value):
            if names[choose[j]][0] != "mass":
                ints[j] = max(0, round(float(y) / np.linalg.norm(sys[2][j]) * n * n))
        factors = []
        for z, c in zip(sys[3], cons[2:]):
            q = c.dual_value / max(np.linalg.norm(z.reshape(len(z) ** 2, -1), axis=1))
            vals, vecs = np.linalg.eigh((q + q.T) / 2)
            inds = vals > 1e-13
            l = np.rint((vecs[:, inds] * np.sqrt(vals[inds])).T * n).astype(np.int64)
            factors.append(l.tolist())
        out = {
            "rho": str(rho),
            "weights": [[int(i), str(t)] for i, t in zip(choose, ints) if t],
            "factors": factors,
        }
        maximum = verify(out)
        if maximum < 0:
            print(
                "FINITE CERT",
                rho,
                "max per atom",
                maximum,
                "active",
                len(out["weights"]),
                "cuts",
                sum(names[i][0] == "cut" for i, _ in out["weights"]),
                "ranks",
                [len(y) for y in factors],
                flush=True,
            )
            return out
    return None


def verify(data):
    rho = F(data["rho"])
    cols, names, grams = coeffs()
    t = table()
    scores = np.zeros(t.width, dtype=object)
    for i, h in data["weights"]:
        assert names[i][0] != "mass" and int(h) >= 0
        a, b = cols[i]
        scores += int(h) * (rho.denominator * a - rho.numerator * b).astype(object)
    for g, L in zip(grams, data["factors"], strict=True):
        m = np.array(L, dtype=object).reshape(-1, len(g))
        scores += (m.T @ m).reshape(-1) @ g.reshape(len(g) ** 2, -1)
    return max(F(int(v), int(h)) for v, h in zip(scores, t.total))


if __name__ == "__main__":
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    a, b = 34665000, 34670000
    while b - a > 2:
        k = (a + b) // 2
        z = solve(model(F(k, 10**8))[0])
        if z[2] > 0:
            a = k
        else:
            b = k
    print("finite transition numeric", a, b, flush=True)
    for extra in [20, 100, 500]:
        r = F(b + extra, 10**8)
        cert = certificate(r)
        if cert is not None:
            Path("cdf_finite_data.json").write_text(json.dumps(cert))
            break
