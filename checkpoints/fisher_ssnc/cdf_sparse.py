import json
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from cdf_finite import coeffs, model, table
from cdf_finite_certificate import certificate, verify
from cdf_solve import solve
from threadpoolctl import threadpool_limits

threadpool_limits(1)


def prune(data):
    rho = F(data["rho"])
    _cols, names, _ = coeffs()
    weights = {i: int(w) for i, w in data["weights"]}
    keep = set(weights)
    positivity = list(range(table().width))
    sys, inds = model(rho, sorted(keep))
    scores = {i: weights[i] * max(abs(row)) for i, row in zip(inds, sys[2])}
    for j in sorted(keep, key=lambda j: scores[j]):
        ids = positivity + sorted(keep - {j})
        ans = solve(model(rho, ids)[0])
        if ans[2] < -1e-10:
            keep.remove(j)
    ids = positivity + sorted(keep)
    sys, _ = model(rho, ids)
    _ix, _x, _gap, cons, active = solve(sys)
    n = 10**12
    ww = []
    for j, v in zip(active, cons[1].dual_value):
        if ids[j] in keep:
            k = round(float(v) / np.linalg.norm(sys[2][j]) * n * n)
            if k > 0:
                ww.append([ids[j], str(k)])
    for cutoff in [1e-8, 1e-10, 1e-13, 0]:
        fac = []
        for z, c in zip(sys[3], cons[2:]):
            q = c.dual_value / max(np.linalg.norm(z.reshape(len(z) ** 2, -1), axis=1))
            val, vec = np.linalg.eigh((q + q.T) / 2)
            use = val > cutoff
            fac.append(
                np.rint((vec[:, use] * np.sqrt(val[use])).T * n)
                .astype(np.int64)
                .tolist()
            )
        out = {"rho": str(rho), "weights": ww, "factors": fac}
        if verify(out) < 0:
            print(
                "sparse finite",
                str(rho),
                len(ww),
                "cut rows",
                [(names[i][1], i) for i, z in ww if names[i][0] == "cut"],
                "ranks",
                [len(x) for x in fac],
                "max",
                str(verify(out)),
                flush=True,
            )
            return out
    raise ValueError("sparse integer certificate")


if __name__ == "__main__":
    p = Path("cdf_finite_data.json")
    if p.exists():
        old = json.loads(p.read_text())
    else:
        old = certificate(F(34665421, 10**8))
    Path("cdf_finite_sparse.json").write_text(json.dumps(prune(old)))
