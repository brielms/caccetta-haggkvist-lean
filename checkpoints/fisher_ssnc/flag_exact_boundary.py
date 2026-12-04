"""Algebraic boundary of the four-vertex outregular flag SDP.

The nine equations are the Schur complement equations and stationarity on the
active face. A full dual, including the flags absent from this face, is needed
to turn a root into an optimum.
"""

from functools import lru_cache

import numpy as np
import sympy as sp
from flag_rational import independent
from sympy.polys.matrices import DomainMatrix
from weighted_flag_tables import Tables, patterns

ZERO = [1, 2, 4, 10, 11, 13, 14, 16, 17, 19, 23, 27]
FREE = [22, 28, 29, 30, 31]


# Rows in order are the symmetric missing-root flags, antisymmetric missing-root
# flags, then flags on an ordered arc. Integer scalings do not affect positivity.
def block_tables(t):
    _, n, a = t.grams()
    e = np.eye(9, dtype=np.int64)
    ns = np.stack([e[0], e[1] + e[3], e[4], e[8], e[2] + e[6] - e[1] - e[3]])
    na = np.stack([e[1] - e[3], e[2] - e[6] - e[1] + e[3]])
    ns = np.einsum("iu,uvk,jv->ijk", ns, n, ns)
    na = np.einsum("iu,uvk,jv->ijk", na, n, na)
    # Remove the two exact outdegree relations. Leave one nonsingular 5x5
    # pivot minor followed by its sixth flag.
    ids = [0, 2, 3, 5, 7, 6]
    return ns, na, a[ids][:, ids]


@lru_cache(None)
def tables():
    t = Tables(4)
    L, R = t.equalities()
    G = block_tables(t)
    r = sp.Symbol("r")
    ll = np.vstack((t.total, L))
    rr = np.vstack((np.zeros(t.width, dtype=int), R))
    rows = independent(
        sp.Matrix(ll.tolist()) - sp.Rational(7, 20) * sp.Matrix(rr.tolist())
    )
    A = sp.Matrix(ll[rows].tolist()) - r * sp.Matrix(rr[rows].tolist())
    A = A.col_join(sp.Matrix([G[1][0, 0].tolist()]))
    fixed = FREE + ZERO
    unknown = [i for i in range(32) if i not in fixed]
    m = A[:, unknown]
    b = (
        sp.Matrix([int(i == 0) for i in rows] + [0])
        .row_join(-A[:, FREE])
        .row_join(sp.Matrix([0] * len(rows) + [1]))
        .row_join(-A[:, ZERO])
    )
    md = DomainMatrix.from_Matrix(m)
    bd = DomainMatrix.from_Matrix(b).convert_to(md.domain)
    num, den = md.solve_den(bd)
    denexpr = md.domain.to_sympy(den)
    reduced = num.to_Matrix().applyfunc(lambda h: sp.cancel(h / denexpr))
    # A single denominator D(r) and integer coefficient polynomials give the
    # entire affine family of moment vectors on the equality space.
    D = sp.lcm([sp.denom(h) for h in reduced])
    co = sp.zeros(32, 19)
    for i, u in enumerate(unknown):
        for j in range(19):
            co[u, j] = sp.cancel(D * reduced[i, j])
    for j, u in enumerate(FREE):
        co[u, 1 + j] = D
    for j, u in enumerate(ZERO):
        co[u, 7 + j] = D
    den0, _prim = sp.Poly(D, r).clear_denoms()
    multiplier = sp.ilcm(
        int(den0), *[int(sp.denom(v)) for h in co for v in sp.Poly(h, r).all_coeffs()]
    )
    D = sp.expand(D * multiplier)
    co = co * multiplier

    def coeff(h):
        return tuple(int(v) for v in sp.Poly(h, r).all_coeffs())

    # For each Gram block and affine parameter, collect the polynomials in r.
    out = []
    for g in G:
        flat = sp.Matrix(g.reshape(-1, 32).tolist()) * co
        out.append(
            [
                [
                    [coeff(flat[i * len(g) + j, k]) for j in range(len(g))]
                    for i in range(len(g))
                ]
                for k in range(19)
            ]
        )
    pr = [[coeff(co[i, j]) for j in range(19)] for i in range(32)]
    # Every raw rooted equality, including the rows removed by rank selection.
    whole = sp.Matrix(ll.tolist()) - r * sp.Matrix(rr.tolist())
    rhs = sp.zeros(whole.rows, 19)
    rhs[0, 0] = D
    assert all(sp.expand(v) == 0 for v in whole * co - rhs)
    # Conditional outdegree null directions and the missing-root swap split.
    raw = list(t.grams())
    for typ, mat in enumerate(raw[1:]):
        states = [
            (a, b) for a in range(3) for b in range(3) if (typ, a, b) in patterns(3)
        ]
        for vertex in range(2):
            null = sp.Matrix([int(st[vertex] == 1) - r for st in states])
            for i in range(len(mat)):
                assert all(
                    sp.expand(v) == 0 for v in null.T * sp.Matrix(mat[i].tolist()) * co
                )
    assert all(
        sp.expand(v) == 0
        for v in (sp.Matrix([[0, 1, 0]]) - r * sp.Matrix([[1, 0, 0]]))
        * sp.Matrix(raw[0].reshape(3, -1).tolist())
        * sp.diag(co, co, co)
    )
    # A collision-free, dissociated model fixes disjoint pair events at order four.
    pair = [1 - 2 * r, r, r]
    for a in range(3):
        for b0 in range(3):
            h = sp.Matrix([t.event({(0, 1): a, (2, 3): b0}).tolist()]) * co
            h[0] -= D * pair[a] * pair[b0]
            assert all(sp.expand(v) == 0 for v in h)
    # On the selected face the fifth symmetric missing-root vector is null.
    # The antisymmetric block is zero there and varies only in entry (0,0)
    # along the additional m direction.
    for k in range(7):
        assert all(v == (0,) for v in out[0][k][4])
        for i in range(2):
            for j in range(2):
                assert out[1][k][i][j] == (coeff(D) if (i, j, k) == (0, 0, 6) else (0,))
    return coeff(D), out, pr, rows, coeff(m.det(method="domain-ge"))


def polyval(coeff, x):
    v = coeff[0]
    for a in coeff[1:]:
        v = v * x + a
    return v


def scalars(r, all_dirs=False):
    d, g, _p, _, _ = tables()
    dr = polyval(d, r)
    k = 19 if all_dirs else 6
    return [
        [[[polyval(e, r) / dr for e in row] for row in m] for m in block[:k]]
        for block in g
    ]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def matrix_solve(m, b):
    """No pivot swaps. All pivot intervals are checked when verifying the box."""
    n = len(m)
    a = [list(x) + list(y) for x, y in zip(m, b)]
    for j in range(n):
        for i in range(j + 1, n):
            t = a[i][j] / a[j][j]
            for k in range(j + 1, len(a[i])):
                a[i][k] = a[i][k] - t * a[j][k]
    s = [None] * n
    for i in reversed(range(n)):
        s[i] = [
            (a[i][k] - sum(a[i][j] * s[j][k - n] for j in range(i + 1, n))) / a[i][i]
            for k in range(n, len(a[i]))
        ]
    return s


def schur(m, rank):
    n = len(m)
    w = matrix_solve([row[:rank] for row in m[:rank]], [row[rank:] for row in m[:rank]])
    v = [[-u for u in row] for row in w] + [
        [int(i == j) for j in range(n - rank)] for i in range(n - rank)
    ]
    h = [
        [sum(m[i][j] * v[j][k] for j in range(n)) for k in range(n - rank)]
        for i in range(rank, n)
    ]
    return h, list(zip(*v))


def evaluate(coords, full=False):
    r = coords[0]
    z = [1] + list(coords[1:6])
    l1, l2, l3 = coords[6:9]
    mats = scalars(r, full)
    g = [
        [
            [dot(z, [b[h][i][j] for h in range(6)]) for j in range(len(b[0]))]
            for i in range(len(b[0]))
        ]
        for b in mats
    ]
    sn, kn = schur(g[0], 2)
    sa, ka = schur(g[2], 5)

    def entry(w, q, v):
        return sum(x * dot(row, v) for x, row in zip(w, q))

    slopes = []
    for k in range(1, 19 if full else 6):
        m = mats[0][k]
        slopes.append(
            entry(ka[0], mats[2][k], ka[0])
            + l1 * entry(kn[0], m, kn[0])
            + 2 * l2 * entry(kn[0], m, kn[1])
            + l3 * entry(kn[1], m, kn[1])
        )
    f = [sn[0][0], sn[0][1], sn[1][1], sa[0][0]] + slopes[:5]
    return (f, g, kn, ka, mats, slopes) if full else f


def scout():
    from scipy.optimize import root

    r = 0.35866389946
    z = [
        r,
        0.000514246734,
        0.015851396908,
        0.000128151711,
        0.00015258367,
        0.007370710753,
    ]
    zero = np.array(evaluate(z + [0, 0, 0])[4:])
    a = np.array([np.array(evaluate(z + v)[4:]) - zero for v in np.eye(3).tolist()]).T
    lam = np.linalg.lstsq(a, -zero, rcond=None)[0]
    init = z + list(lam)
    sol = root(evaluate, init, tol=1e-11)
    print("seed", init, "max", max(abs(np.array(evaluate(init)))), flush=True)
    print("root", sol.success, sol.x.tolist(), "max", max(abs(sol.fun)), flush=True)
    return sol.x.tolist()


if __name__ == "__main__":
    print("D", tables()[0], flush=True)
    scout()
