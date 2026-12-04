"""Exact isolation, primal positivity and separating dual for the N=4 optimum."""

import json
from fractions import Fraction as F
from pathlib import Path

import sympy as sp
from flag_exact_boundary import ZERO, dot, evaluate, polyval, tables
from flag_interval import SCALE, Box, Jet
from weighted_flag_tables import Tables


def positive(matrix):
    a = [list(row) for row in matrix]
    for i in range(len(a)):
        assert a[i][i].lo > 0, "positive pivot required"
        for j in range(i + 1, len(a)):
            ratio = a[j][i] / a[i][i]
            for k in range(i + 1, len(a)):
                a[j][k] = a[j][k] - ratio * a[i][k]


def isolate(center):
    radius = SCALE // 10**45
    box = [Box(x.lo - radius, x.hi + radius) for x in center]
    d = len(box)
    jac = [
        v.d
        for v in evaluate(
            [
                Jet(x, [Box.cast(int(i == j)) for j in range(d)])
                for i, x in enumerate(box)
            ]
        )
    ]
    mid = sp.Matrix([[sp.Rational(z.lo + z.hi, 2 * SCALE) for z in row] for row in jac])
    y = [[Box.cast(F(v)) for v in row] for row in mid.inv().tolist()]
    f = evaluate(center)
    residual = max(dot(row, f).mag() for row in y)
    bound = max(
        sum((int(i == j) - dot(a, [row[j] for row in jac])).mag() for j in range(d))
        for i, a in enumerate(y)
    )
    assert bound < SCALE // 4 and residual < radius // 2
    return box, F(bound, SCALE), F(residual, SCALE)


def full_certificate(data):
    centers = [Box.cast(v) for v in data["center"]]
    box, jac_bound, residual = isolate(centers)
    r = box[0]
    d, _, co, _, elim_det = tables()
    determinant = polyval(elim_det, r)
    assert determinant.hi < 0 or determinant.lo > 0
    dr = polyval(d, r)
    scores = [dot([1] + box[1:6], [polyval(h, r) / dr for h in row[:6]]) for row in co]
    assert all(scores[j].lo > 0 for j in range(32) if j not in ZERO)
    assert all(all(v == (0,) for v in co[j][:6]) for j in ZERO)
    _f, g, kn, _ka, mat, slopes = evaluate(box, True)
    positive([row[:2] for row in g[0][:2]])
    positive([row[:5] for row in g[2][:5]])
    one = next(iter(Tables(4).grams()))

    def atrow(v):
        return sum(int(a) * b for a, b in zip(v, scores))

    positive([[atrow(one[i, j]) for j in [0, 2]] for i in [0, 2]])
    # Check selected bases modulo the two known null directions. The ordered
    # arc basis omits states (0,1),(1,1); their two-row determinant is nonzero.
    arc_states = [(a, b) for a in range(3) for b in range(3) if (a, b) != (2, 1)]
    om = [arc_states[j] for j in [1, 4]]
    det = (int(om[0][0] == 1) - r) * (int(om[1][1] == 1) - r) - (
        int(om[1][0] == 1) - r
    ) * (int(om[0][1] == 1) - r)
    assert det.hi < 0 or det.lo > 0
    # The missing-root bases eliminate the symmetric f12+f21 and the
    # antisymmetric f12-f21 by the two degree laws. Their coefficients are
    # 1-2*r and 1 respectively.
    assert (1 - 2 * r).lo > 0

    u, v, w, h, k = [Box.cast(a) for a in data["extra"]]
    # Stationarity in m fixes the first antisymmetric coefficient exactly.
    m = -slopes[5]
    ln = [[box[6], box[7], u], [box[7], box[8], v], [u, v, w]]
    la = [[m, h], [h, k]]
    positive(ln)
    positive(la)

    def entry(l, mat, r):
        return sum(x * dot(row, r) for x, row in zip(l, mat))

    slack = []
    for i in range(len(ZERO)):
        j = i + 7
        a = mat[0][j]
        b = mat[1][j]
        extra = (
            2 * u * entry(kn[0], a, kn[2])
            + 2 * v * entry(kn[1], a, kn[2])
            + w * entry(kn[2], a, kn[2])
        )
        extra += m * b[0][0] + 2 * h * b[0][1] + k * b[1][1]
        slack.append(-slopes[j - 1] - extra)
    assert min(x.lo for x in slack) * 100 > SCALE
    least_mass = min(scores[j].lo for j in range(32) if j not in ZERO)
    assert least_mass * 100000 > 9 * SCALE
    return {
        "rho_center": data["center"][0],
        "isolating_radius": "1e-45",
        "contraction_norm_lt": "1/4",
        "center_correction_lt": "5e-46",
        "least_positive_host_mass_gt": "9/100000",
        "dual_missing_flag_margin_gt": "1/100",
        "jacobian_bound": float(jac_bound),
        "center_residual": float(residual),
    }


if __name__ == "__main__":
    path = Path("flag_algebraic_seed.json")
    if not path.exists():
        path = Path(__file__).with_name(path.name)
    print(json.dumps(full_certificate(json.loads(path.read_text())), indent=2))
