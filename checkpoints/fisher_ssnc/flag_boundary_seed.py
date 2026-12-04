"""Numerical discovery of the algebraic root and a strictly complementary dual."""

import json

import cvxpy as cp
import mpmath as mp
import numpy as np
from flag_exact_boundary import evaluate, scout


def dual_extra(c):
    _, _g, kn, _ka, blocks, slopes = evaluate(c, True)
    k = np.array(kn)
    h = np.array(slopes)

    def extra(j):
        b = k @ np.array(blocks[0][j]) @ k.T
        a = np.array(blocks[1][j])
        return [2 * b[0, 2], 2 * b[1, 2], b[2, 2], a[0, 0], 2 * a[0, 1], a[1, 1]]

    E = np.array([extra(j) for j in range(1, 19)])
    print("extra tangent residual", np.max(abs(E[:5])), "m", E[5], flush=True)
    d = cp.Variable(6)
    margin = cp.Variable()
    sn = cp.bmat([[c[6], c[7], d[0]], [c[7], c[8], d[1]], [d[0], d[1], d[2]]])
    sa = cp.bmat([[d[3], d[4]], [d[4], d[5]]])
    cons = [
        h[5] + E[5] @ d == 0,
        -h[6:] - E[6:] @ d >= margin,
        sn - margin * np.eye(3) >> 0,
        sa - margin * np.eye(2) >> 0,
    ]
    pr = cp.Problem(cp.Maximize(margin), cons)
    pr.solve(solver="CLARABEL")
    print("full dual", d.value, "margin", margin.value, flush=True)
    return d.value


if __name__ == "__main__":
    initial = scout()
    d = dual_extra(initial)
    mp.mp.dps = 140
    root = mp.findroot(
        lambda *x: tuple(evaluate(x)),
        tuple(mp.mpf(str(a)) for a in initial),
        tol=mp.mpf("1e-128"),
        maxsteps=12,
    )
    xs = [mp.nstr(x, 110) for x in root]
    print("root", xs, flush=True)
    extra = [str(round(float(d[i]), 5)) for i in [0, 1, 2, 4, 5]]
    with open("flag_algebraic_seed.json", "w") as f:
        json.dump({"center": xs, "extra": extra}, f, indent=2)
