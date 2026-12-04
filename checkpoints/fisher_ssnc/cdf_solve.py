"""Numerical discovery and exact rational separation for four-vertex CDF flags."""

from fractions import Fraction as F

import cvxpy as cp
import numpy as np
from scipy.linalg import qr


def solve(system, solver="CLARABEL"):
    a, b, g, blocks = system
    norms = np.linalg.norm(a, axis=1)
    ix = np.flatnonzero(norms)
    _, rr, piv = qr((a[ix] / norms[ix, None]).T, mode="economic", pivoting=True)
    ids = ix[piv[: sum(abs(rr.diagonal()) > 1e-9)]]
    lens = np.linalg.norm(g, axis=1)
    augmented = np.column_stack((a[ids], -b[ids])) / norms[ids, None]
    q = np.linalg.qr(augmented.T, mode="reduced")[0]
    aug_g = np.column_stack((g, np.zeros(len(g)))) / lens[:, None]
    # Universal cuts include the constant outdegree equalities themselves.
    # Removing such rows from the margin objective retains strict-feasibility information.
    keep = np.flatnonzero(np.linalg.norm(aug_g - (aug_g @ q) @ q.T, axis=1) > 1e-9)
    v = cp.Variable(a.shape[1])
    margin = cp.Variable()
    cons = [
        (a[ids] / norms[ids, None]) @ v == b[ids] / norms[ids],
        (g[keep] / lens[keep, None]) @ v >= margin,
    ]
    for block in blocks:
        k = len(block)
        op = block.reshape(k * k, -1)
        scale = max(np.linalg.norm(op, axis=1))
        m = cp.reshape((op / scale) @ v, (k, k), order="C")
        cons.append((m + m.T) / 2 - margin * np.eye(k) >> 0)
    pr = cp.Problem(cp.Maximize(margin), cons)
    if solver == "SDPA":
        pr.solve(
            solver="SDPA",
            maxIteration=250,
            epsilonStar=1e-26,
            epsilonDash=1e-26,
            precision=192,
            printLevel="no",
            numThreads=1,
        )
    else:
        try:
            pr.solve(
                solver="CLARABEL",
                tol_gap_abs=2e-12,
                tol_gap_rel=2e-12,
                tol_feas=2e-12,
                max_iter=500,
            )
        except cp.SolverError:
            pr.solve(solver="CLARABEL", max_iter=350)
    return ids, v.value, margin.value, cons, keep


def exact_dual(system, result):
    a, b, g, blocks = system
    ids, _v, _margin, cons, keep = result
    den = 10**40

    def scaled(x):
        return round(F.from_float(float(x)) * den)

    y = [0] * len(b)
    for j, i in enumerate(ids):
        y[i] = scaled(cons[0].dual_value[j] / np.linalg.norm(a[i]))
    lam = [0] * len(g)
    for i, x in zip(keep, cons[1].dual_value):
        lam[i] = max(0, scaled(x / np.linalg.norm(g[i])))
    factors = []
    for con, z in zip(cons[2:], blocks):
        k = len(z)
        scale = max(np.linalg.norm(z.reshape(k * k, -1), axis=1))
        q = (con.dual_value + con.dual_value.T) / (2 * scale)
        vals, vecs = np.linalg.eigh(q)
        fac = vecs * np.sqrt(np.maximum(vals, 0))
        factors.append([[str(scaled(x)) for x in row] for row in fac])
    data = {
        "scale": str(den),
        "y": list(map(str, y)),
        "weights": list(map(str, lam)),
        "gram_factors": factors,
    }
    residual, _, unit, _ = dual_cost(system, data)
    data["shift"] = str(max(0, *[-(int(z) // int(u)) for z, u in zip(residual, unit)]))
    return data


def dual_cost(system, data):
    a, b, g, blocks = system
    den = int(data["scale"])
    y = np.array(list(map(int, data["y"])), dtype=object)
    lam = np.array(list(map(int, data["weights"])), dtype=object)
    assert min(lam) >= 0
    rem = den * (a.T @ y - g.T @ lam)
    for z, f in zip(blocks, data["gram_factors"], strict=True):
        l = np.array([[int(x) for x in row] for row in f], dtype=object)
        assert l.shape == (len(z), len(z))
        rem -= (l @ l.T).reshape(-1) @ z.reshape(len(z) ** 2, -1)
    unit = a[b == 1].sum(axis=0).astype(object)
    assert min(unit) > 0
    return rem, den * int(b @ y), unit, int(sum(b))


def check_dual(system, data):
    rem, cost, unit, k = dual_cost(system, data)
    shift = int(data["shift"])
    assert min(rem + shift * unit) >= 0
    upper = F(cost + shift * k, int(data["scale"]) ** 2)
    assert upper < 0
    return upper
