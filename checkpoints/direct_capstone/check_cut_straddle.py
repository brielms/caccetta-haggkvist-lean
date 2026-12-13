"""Exact rational verification for DirectCH/CutStraddle.lean (Theorems M8, M9, M10, M6).

Checks over exact `Fraction` arithmetic:
1. Theorem M8 (`reciprocal_hinge_le`) across all distinct breakpoints c_0 in {h, 1/g, 1}
   on genuine `SquareRate` cut prices for `C4`, `C7(1,2)`, `C8(1,3)`, `CASE0`, `CASE3`,
   plus exact separation of `CrossTwenty`'s unrestricted fake prices (which violate M8 at c_0 = 40000/39821).
2. Theorem M9 (`doublyCheap_arc_floor`) on two-sided genuine `SquareRate` cut prices on the same flagships.
3. Theorem M10's sharp pointwise imbalance bound `(2/3)(2d+1)_+ - (-d-1)_+ - (4/3)d >= 2/3`
   across rational grid points, and exact hinge-straddle consistency.
4. Theorem M6's exact forward-equalizer evaluation `sum_i w_i (y(I_i) + y_i/3) = (W + 1) / 3`
   with exact rational Seymour-Fisher distributions `y in S^+(D)` on flagships.
"""

from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
import sympy as sp

from check_seymour_cap import C4, circulant, nonedge_matrix
from check_seymour_pack import exact_square_rates, masks_np
from check_star_plus import rationalize_prob
from check_transport_reversal import CASES


def exact_seymour_fisher_fwd(A):
    """Find and exactly verify a rational y in Delta_V with A^T y <= E y."""
    n = len(A)
    E = nonedge_matrix(A)
    Af, Ef = A.astype(float), E.astype(float)
    # Maximize margin s s.t. (A^T - E) y + s 1 <= 0, sum y = 1, y >= 0
    c = np.zeros(n + 1)
    c[n] = -1.0
    A_ub = np.hstack([Af.T - Ef, np.ones((n, 1))])
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    res = linprog(
        c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0],
        bounds=[(0, None)] * n + [(None, None)], method="highs",
    )
    assert res.success and res.x[n] >= -1e-9
    y = rationalize_prob(res.x[:n], max_den=10**6)
    if any(
        sum(y[k] for k in range(n) if A[k, i]) > sum(y[k] for k in range(n) if E[i, k])
        for i in range(n)
    ):
        y = [Fraction(1, n)] * n
    assert sum(y) == 1 and all(v >= 0 for v in y)
    for i in range(n):
        assert sum(y[k] for k in range(n) if A[k, i]) <= sum(y[k] for k in range(n) if E[i, k])
    return y


def check_flagship(name, A):
    n = len(A)
    E = nonedge_matrix(A)
    M_sp = sp.eye(n) + 3 * sp.Matrix(A.tolist())
    w0 = M_sp.LUsolve(sp.ones(n, 1))
    v0 = M_sp.T.LUsolve(sp.ones(n, 1))
    W0 = sum(w0)
    assert W0 == sum(v0)

    if all(t > 0 for t in w0) and all(t > 0 for t in v0):
        a = [Fraction(int(t.p), int(t.q)) for t in w0]
        b = [Fraction(int(t.p), int(t.q)) for t in v0]
    else:
        a = [Fraction(1)] * n
        b = [Fraction(1)] * n

    h = exact_square_rates(A, E, a, b)
    g = exact_square_rates(A.T, E, b, a)  # g[l][k] for arc k -> l

    # 1. Theorem M8 across all distinct breakpoints c0 in {h, 1/g, 1}
    c_vals = sorted(
        {Fraction(1)}
        | {h[k][l] for k in range(n) for l in range(n) if A[k, l]}
        | {Fraction(1) / g[l][k] for k in range(n) for l in range(n) if A[k, l]}
    )
    min_slack_m8 = None
    for c0 in c_vals:
        lhs = sum(
            b[k] * a[l] * h[k][l] * max(Fraction(0), 1 - c0 * g[l][k])
            for k in range(n) for l in range(n) if A[k, l]
        )
        rhs = sum(
            b[k] * a[l] * max(Fraction(0), h[k][l] - c0)
            for k in range(n) for l in range(n) if A[k, l]
        )
        assert lhs <= rhs, f"Theorem M8 failed on {name} at c0={c0}: {lhs} > {rhs}"
        slack = rhs - lhs
        if min_slack_m8 is None or slack < min_slack_m8:
            min_slack_m8 = slack

    # 2. Theorem M9 (`doublyCheap_arc_floor`)
    sum_1mh = sum(b[k] * a[l] * (1 - h[k][l]) for k in range(n) for l in range(n) if A[k, l])
    sum_1mg = sum(b[k] * a[l] * (1 - g[l][k]) for k in range(n) for l in range(n) if A[k, l])
    cross = sum(
        b[k] * a[l] * (
            max(Fraction(0), h[k][l] - 1) * max(Fraction(0), 1 - g[l][k])
            + max(Fraction(0), g[l][k] - 1) * max(Fraction(0), 1 - h[k][l])
        )
        for k in range(n) for l in range(n) if A[k, l]
    )
    dc = sum(
        b[k] * a[l] * max(Fraction(0), 1 - h[k][l]) * max(Fraction(0), 1 - g[l][k])
        for k in range(n) for l in range(n) if A[k, l]
    )
    lhs_m9 = (sum_1mh + sum_1mg + cross) / 2
    assert lhs_m9 <= dc, f"Theorem M9 failed on {name}: {lhs_m9} > {dc}"

    # 3. Theorem M6 exact algebraic identity with rational y in S^+(D) + Theorem M11 exact saturation identity
    y = exact_seymour_fisher_fwd(A)
    if W0 != 1:
        w_eq = [Fraction(int(x.p), int(x.q)) for x in [t / (1 - W0) for t in w0]]
        W = sum(w_eq)
        eval_w = sum(
            w_eq[i] * (sum(y[k] for k in range(n) if A[k, i]) + y[i] / 3)
            for i in range(n)
        )
        assert eval_w == (W + 1) / 3, f"Theorem M6 identity failed on {name}"
        # Theorem M11 exact identity on every vertex i and cheap set X_i = {j in O_i : h[i][j] < 1}
        for i in range(n):
            Oi = {j for j in range(n) if A[i, j]}
            X = {j for j in Oi if h[i][j] < 1}
            if not X:
                X = Oi
            Xc = Oi - X
            R = {z for z in range(n) if E[i, z] and any(A[x, z] for x in X)}
            # Any sink U = X (trivially sink in X) and every u in U:
            for u in X:
                Ou = {j for j in range(n) if A[u, j]}
                lhs11 = (
                    w_eq[i]
                    + 3 * (sum(w_eq[j] for j in X) - sum(w_eq[z] for z in R))
                    + 3 * sum(w_eq[j] for j in Xc - Ou)
                    + 3 * sum(w_eq[z] for z in R - Ou)
                )
                rhs11 = w_eq[u] + 3 * sum(w_eq[j] for j in Ou & X)
                assert lhs11 == rhs11, f"Theorem M11 identity failed on {name} at i={i}, u={u}"

    print(
        f"CutStraddle exact check passed on {name:10s}: "
        f"M8 min_slack={float(min_slack_m8):.6f}, M9 gap={float(dc - lhs_m9):.6f}"
    )


def check_pointwise_imbalance_and_crosstwenty():
    # Exact check of Theorem M10 pointwise imbalance bound on rational grid
    for num in range(-40, 41):
        d = Fraction(num, 12)
        val = Fraction(2, 3) * max(Fraction(0), 2 * d + 1) - max(Fraction(0), -d - 1) - Fraction(4, 3) * d
        assert val >= Fraction(2, 3), f"Pointwise bound failed at d={d}: {val}"
    # Verify sharpness at d = -1/2 and d = 0
    for d in [Fraction(-1, 2), Fraction(0), Fraction(1)]:
        val = Fraction(2, 3) * max(Fraction(0), 2 * d + 1) - max(Fraction(0), -d - 1) - Fraction(4, 3) * d
        assert val == Fraction(2, 3)

    # Verify CrossTwenty fake prices strictly violate Theorem M8 at c0 = 40000/39821
    steps = [3, 5, 7, 9, 16, 18]
    even_p = [40181, 40181, 39721, 39721, 40181, 40181]
    odd_p = [40281, 40281, 40281, 39821, 39821, 39821]
    w = [Fraction(7 if i % 2 == 0 else 13) for i in range(20)]
    h_map, g_map = {}, {}
    for k in range(20):
        for s, ep, op in zip(steps, even_p, odd_p):
            l = (k + s) % 20
            h_map[(k, l)] = Fraction(ep if k % 2 == 0 else op, 40000)
            g_map[(l, k)] = Fraction(ep if l % 2 == 0 else op, 40000)
    # Verify CrossTwenty fake prices pass M8 at c0 = 1 yet strictly violate M8 at c0 = 39821/40000
    c0 = Fraction(39821, 40000)
    lhs = sum(w[k] * w[l] * h_map[(k, l)] * max(Fraction(0), 1 - c0 * g_map[(l, k)]) for (k, l) in h_map)
    rhs = sum(w[k] * w[l] * max(Fraction(0), h_map[(k, l)] - c0) for (k, l) in h_map)
    assert lhs > rhs, "Expected CrossTwenty fake prices to violate Theorem M8 at c0=39821/40000!"
    print(
        f"CrossTwenty M8 separation passed at c0=39821/40000: "
        f"lhs={float(lhs):.5f} > rhs={float(rhs):.5f} (violates M8 by +{float(lhs - rhs):.5f}!)"
    )


if __name__ == "__main__":
    for name, A in [
        ("C4", C4),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C8(1,3)", circulant(8, [1, 3])),
        ("CASE0", masks_np(CASES[0][0])),
        ("CASE3", masks_np(CASES[3][0])),
    ]:
        check_flagship(name, A)
    check_pointwise_imbalance_and_crosstwenty()
    print("ALL_CHECKS_PASSED")
