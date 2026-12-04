"""Produce or check exact rational certificates at rational slices of the order-four SDP."""

import argparse
import json
import warnings
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.linalg import qr
from weighted_flag_tables import Tables


def rational_matrix(a):
    return sp.Matrix(a.tolist())


def exact_rows(table, rho):
    l, r = table.equalities()
    return rational_matrix(np.vstack([table.total, l])) - sp.Rational(
        rho
    ) * rational_matrix(np.vstack([np.zeros_like(table.total), r]))


def independent(a):
    mat = np.array(a, float)
    _, rr, piv = qr(mat.T, mode="economic", pivoting=True)
    return [int(i) for i in piv[: sum(abs(rr.diagonal()) > 1e-9)]]


def basis(t, rho):
    """Delete a dependent outdegree flag at each root; equalities recover its row."""
    blocks = list(t.grams())
    indices = [[0, 2]]
    for typ, block in enumerate(blocks[1:]):
        states = [
            (a, b)
            for a in range(3)
            for b in range(3)
            if not (typ == 1 and (a, b) == (2, 1))
        ]
        # The omitted two-by-two minor of the outdegree relations has
        # determinant of absolute value 1-rho. Store a platform-independent basis.
        assert rho != 1
        indices.append(
            [i for i, state in enumerate(states) if state not in ((1, 1), (0, 1))]
        )
    return [g[ix][:, ix] for g, ix in zip(blocks, indices)]


def solve(t, rho):
    import cvxpy as cp

    try:
        from threadpoolctl import threadpool_limits

        threadpool_limits(1)
    except ImportError:
        pass
    warnings.filterwarnings("ignore", category=UserWarning)
    a = exact_rows(t, rho)
    rows = independent(a)
    a = a[rows, :]
    rhs = sp.Matrix([int(i == 0) for i in rows])
    af = np.array(a, float)
    scales = np.linalg.norm(af, axis=1)
    x = cp.Variable(t.width)
    eps = cp.Variable()
    cs = [(af / scales[:, None]) @ x == np.array(rhs, float).ravel() / scales, x >= eps]
    blocks = basis(t, rho)
    for g in blocks:
        n = len(g)
        v = cp.reshape(g.reshape(n * n, -1) @ x, (n, n), order="C")
        cs.append((v + v.T) * 0.5 - eps * np.eye(n) >> 0)
    pr = cp.Problem(cp.Maximize(eps), cs)
    try:
        pr.solve(
            solver="CLARABEL",
            tol_gap_abs=5e-14,
            tol_gap_rel=5e-14,
            tol_feas=5e-14,
            max_iter=700,
        )
    except cp.SolverError:
        pr.solve(solver="CLARABEL", max_iter=400)
    return (
        a,
        rhs,
        rows,
        blocks,
        x.value,
        cs[0].dual_value / scales,
        [k.dual_value for k in cs[2:]],
        eps.value,
    )


def gram(g, p):
    return sp.Matrix(
        len(g), len(g), lambda i, j: sum(int(w) * u for w, u in zip(g[i, j], p) if w)
    )


def positive(m):
    return all(m[:k, :k].det() > 0 for k in range(1, m.rows + 1))


def primal(t, rho):
    a, b, _, _, x, _, _, _eps = solve(t, rho)
    den = 10**18
    p = sp.Matrix([sp.Rational(round(float(v) * den), den) for v in x])
    piv = independent(a.T)
    delta = a[:, piv].inv() * (b - a * p)
    for j, d in zip(piv, delta):
        p[j] += d
    assert min(p) > 0
    assert exact_rows(t, rho) * p == sp.Matrix([1] + [0] * len(t.equalities()[0]))
    assert all(positive(gram(g, p)) for g in basis(t, rho))
    return {"rho": str(rho), "p": [str(v) for v in p]}


def dual(t, rho):
    a, b, rows, blocks, _, y, qs, eps = solve(t, rho)
    den = 10**16
    yr = sp.Matrix([sp.Rational(round(z * den), den) for z in y])
    rem = a.T * yr
    factors = []
    for g, q in zip(blocks, qs):
        eig, u = np.linalg.eigh((q + q.T) / 2)
        l = u * np.sqrt(np.maximum(eig, 0))
        # F captures a binary float exactly; no rounding to a non-PSD matrix.
        qq = sp.Matrix(
            np.vectorize(lambda z: sp.Rational(round(z * den), den), otypes=[object])(
                l
            ).tolist()
        )
        factors.append([[str(v) for v in row] for row in qq.tolist()])
        Q = qq * qq.T
        rem -= sp.Matrix(
            [
                sum(
                    g[i, j, k].item() * Q[i, j]
                    for i in range(len(g))
                    for j in range(len(g))
                    if g[i, j, k]
                )
                for k in range(t.width)
            ]
        )
    add = max(-rem[j] / int(t.total[j]) for j in range(t.width))
    upper = (yr.T * b)[0] + add
    assert upper < 0, (rho, eps, float(upper))
    return {
        "rho": str(rho),
        "rows": rows,
        "dual": [str(v) for v in yr],
        "gram_factors": factors,
        "normalization_shift": str(add),
        "farkas_rhs": str(upper),
    }


def replay(data):
    table = Tables(4)
    primal_data, dual_data = data["primal"], data["dual"]
    lo, hi = F(primal_data["rho"]), F(dual_data["rho"])
    p = sp.Matrix([sp.Rational(v) for v in primal_data["p"]])
    assert min(p) > 0 and exact_rows(table, lo) * p == sp.Matrix(
        [1] + [0] * len(table.equalities()[0])
    )
    assert all(positive(gram(g, p)) for g in basis(table, lo))
    rows = dual_data["rows"]
    y = sp.Matrix([sp.Rational(v) for v in dual_data["dual"]])
    rem = exact_rows(table, hi)[rows, :].T * y
    for block, factor in zip(basis(table, hi), dual_data["gram_factors"], strict=True):
        L = sp.Matrix([[sp.Rational(v) for v in row] for row in factor])
        Q = L * L.T
        rem -= sp.Matrix(block.reshape(len(Q), -1).tolist()).T * Q.reshape(len(Q), 1)
    shift = sp.Rational(dual_data["normalization_shift"])
    assert min(rem + shift * sp.Matrix(table.total.tolist())) >= 0
    rhs = y[rows.index(0)] + shift
    assert rhs == sp.Rational(dual_data["farkas_rhs"]) and rhs < 0
    return {"feasible_rho": str(lo), "infeasible_rho": str(hi), "farkas_rhs": str(rhs)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    parser.add_argument(
        "--data", type=Path, default=Path(__file__).with_name("flag_rational_data.json")
    )
    args = parser.parse_args()
    if args.generate:
        t = Tables(4)
        data = {"primal": primal(t, F("0.35866389")), "dual": dual(t, F("0.35866391"))}
        report = replay(data)
        args.data.write_text(json.dumps(data, indent=2) + "\n")
    else:
        report = replay(json.loads(args.data.read_text()))
    print(json.dumps(report, indent=2))
