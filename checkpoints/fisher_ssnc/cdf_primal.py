"""Rationalize nested marked laws one marginal at a time and verify every cone block."""

from fractions import Fraction as F
from math import gcd, lcm

import numpy as np
import sympy as sp
from flag_colored_certificate import symmetric_psd
from flag_support_model import Marked
from flag_support_model import assemble as one
from scipy.linalg import qr
from weighted_flag_tables import Tables


def projection(a):
    norms = np.linalg.norm(a, axis=1)
    nn = np.flatnonzero(norms)
    _, r, p = qr((a[nn] / norms[nn, None]).T, mode="economic", pivoting=True)
    keep = nn[p[: sum(abs(r.diagonal()) > 1e-9)]]
    m = a[keep]
    piv = qr(m / norms[keep, None], mode="economic", pivoting=True)[2][
        : len(keep)
    ].tolist()
    mat = sp.Matrix(m.tolist())
    return keep, piv, mat, mat[:, piv].inv(method="DM")


def fix(v, rhs, proj):
    ids, piv, m, inv = proj
    corr = inv * (sp.Matrix([rhs[i] for i in ids]) - m * v)
    for i, x in zip(piv, corr):
        v[i] += x
    return v


def recover(rho, x, precision=10**16):
    a, b, _, _ = one(rho, F(1, 100))
    n = Tables(4).width
    h = Marked().width
    ponly = np.all(a[:, n:] == 0, axis=1)
    pproj = projection(a[ponly, :n])
    hproj = projection(a[~ponly, n:])

    def rational(v):
        return sp.Matrix(
            [sp.Rational(round(float(z) * precision), precision) for z in v]
        )

    p = fix(rational(x[:n]), b[ponly].tolist(), pproj)
    y = list(p)
    rhs = sp.Matrix(b[~ponly].tolist()) - sp.Matrix(a[~ponly, :n].tolist()) * p
    for j in range(n, len(x), h):
        y += list(fix(rational(x[j : j + h]), rhs, hproj))
    den = lcm(*(int(z.q) for z in y))
    return {"den": str(den), "v": [str(int(z * den)) for z in y]}


def check(system, data):
    a, b, g, blocks = system
    den = int(data["den"])
    v = np.array([int(x) for x in data["v"]], dtype=object)
    assert den > 0 and np.array_equal(a @ v, b.astype(object) * den)
    slack = g @ v
    assert min(slack) >= 0, f"negative linear row {min(slack) / den}"
    ranks = []
    for z in blocks:
        m = z @ v
        f = 0
        for x in m.flat:
            f = gcd(f, int(x))
        ranks.append(symmetric_psd((m // (f or 1)).tolist()))
    return {
        "variables": len(v),
        "raw_equalities": len(b),
        "inequalities": len(g),
        "zero_rows": sum(int(t == 0) for t in slack),
        "blocks": len(ranks),
        "ranks": ranks,
    }
