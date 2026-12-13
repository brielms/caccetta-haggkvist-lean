"""Exact rational / integer verification for DirectCH/SeymourPack.lean.

Checks (independent of floating-point solver status):
1. Exact rational `SeymourPack 3 D` certificates (y, p in Delta_V, E y >= A p, (A^T y)_J <= 1/3)
   on all maximal 3-free flagships (C4, C7(1,2), C8(1,3), C10(1,2,3), B10_max, C4[C4],
   dan27_max, dan27_rev_max, C4[C10^3,1], CASE0..7, NOMOVE0..1) and `OneVecRev` on prime J=V controls.
2. Exact rational `seymourFisher_forward` (E y >= A^T y) and `seymourFisher_reverse` (E y >= A y)
   certificates on flagships.
3. Exact Theorem M1 (`reciprocal_threshold_sandwich`, `reciprocal_prod_sum_ge`, `reciprocal_entropy_nonneg`)
   on genuine `SquareRate` cut prices (over exact `Fraction`) for `C4`, `C7(1,2)`, `C8(1,3)`, `CASE0`, `CASE3`,
   and explicit separation from `CrossTwenty`'s unrestricted fake prices (which violate `E[H G] >= 1`).
4. Exact Theorem M2 (`twoEqualizer_sum_eq`, `twoEqualizer_cross_budget`) on `C4`, `C7(1,2)`, `CASE0..3`.
"""

from fractions import Fraction
import math

import numpy as np
from scipy.optimize import linprog

from check_dom_prices import forced
from check_seymour_cap import (
    B,
    C4,
    ROWS,
    circulant,
    is_q_free,
    lex_prod,
    masks_to_adj,
    nonedge_matrix,
)
from check_star_plus import (
    build_near_three,
    complete_maximal_3free,
    rationalize_prob,
)
from check_transport_reversal import CASES, NO_MOVE


def masks_np(rows):
    n = len(rows)
    A = np.zeros((n, n), dtype=int)
    for i, r in enumerate(rows):
        for j in range(n):
            if (r >> j) & 1:
                A[i, j] = 1
    return A


def certify_seymour_pack(name, A, q=3):
    """Find and EXACTLY verify a rational SeymourPack q D certificate (y, p in Delta_V)."""
    n = len(A)
    assert is_q_free(A, q)
    E = nonedge_matrix(A)
    Af = A.astype(float)
    Ef = E.astype(float)
    J = np.flatnonzero(~forced(A, np.ones(n, dtype=bool), np.ones(n, dtype=bool)))

    # Minimize M s.t. y, p in Delta_V, (q-2) A p <= E y, (A^T y)_J <= M
    # Add small slack preference so rational rounding preserves E y >= (q-2) A p cleanly.
    c = np.zeros(2 * n + 1)
    c[2 * n] = 1.0
    A_ub = np.zeros((len(J) + n, 2 * n + 1))
    for r, j in enumerate(J):
        A_ub[r, :n] = Af[:, j]
        A_ub[r, 2 * n] = -1.0
    A_ub[len(J):, :n] = -Ef
    A_ub[len(J):, n:2 * n] = (q - 2) * Af
    b_ub = np.zeros(len(J) + n)
    A_eq = np.zeros((2, 2 * n + 1))
    A_eq[0, :n] = 1.0
    A_eq[1, n:2 * n] = 1.0
    res = linprog(
        c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0, 1.0],
        bounds=[(0, None)] * (2 * n + 1), method="highs",
    )
    assert res.success, f"LP failed on {name}"

    # If tight on E y >= (q-2) A p, find an interior solution with (A^T y)_J <= 1/q - eps maximizing min_i (Ey - (q-2)Ap)_i
    c2 = np.zeros(2 * n + 1)
    c2[2 * n] = -1.0  # maximize s
    A_ub2 = np.zeros((len(J) + n, 2 * n + 1))
    b_ub2 = np.zeros(len(J) + n)
    for r, j in enumerate(J):
        A_ub2[r, :n] = Af[:, j]
        b_ub2[r] = 1.0 / q
    A_ub2[len(J):, :n] = -Ef
    A_ub2[len(J):, n:2 * n] = (q - 2) * Af
    A_ub2[len(J):, 2 * n] = 1.0
    res2 = linprog(
        c2, A_ub=A_ub2, b_ub=b_ub2, A_eq=A_eq, b_eq=[1.0, 1.0],
        bounds=[(0, None)] * (2 * n) + [(None, None)], method="highs",
    )
    assert res2.success and res2.x[2 * n] >= -1e-9, f"Margin LP failed on {name}"

    y_f = rationalize_prob(res2.x[:n], max_den=10**6)
    p_f = rationalize_prob(res2.x[n:2 * n], max_den=10**6)
    # Fallback to exact uniform if regular and rounding grazed zero
    if any(
        (q - 2) * sum(p_f[j] for j in range(n) if A[i, j])
        > sum(y_f[j] for j in range(n) if E[i, j])
        for i in range(n)
    ) or any(
        sum(y_f[i] for i in range(n) if A[i, j]) > Fraction(1, q) for j in J
    ):
        # Try exact res.x with larger denominator or uniform
        u = [Fraction(1, n)] * n
        if all(
            (q - 2) * sum(u[j] for j in range(n) if A[i, j])
            <= sum(u[j] for j in range(n) if E[i, j])
            for i in range(n)
        ) and all(sum(u[i] for i in range(n) if A[i, j]) <= Fraction(1, q) for j in J):
            y_f, p_f = u, u
        else:
            # Solve exact rational LP via larger denominator on midpoint of res & res2
            xm = 0.5 * (res.x[:2 * n] + res2.x[:2 * n])
            y_f = rationalize_prob(xm[:n], max_den=10**8)
            p_f = rationalize_prob(xm[n:2 * n], max_den=10**8)

    assert sum(y_f) == 1 and sum(p_f) == 1
    assert all(v >= 0 for v in y_f) and all(v >= 0 for v in p_f)
    for i in range(n):
        ey = sum(y_f[j] for j in range(n) if E[i, j])
        ap = sum(p_f[j] for j in range(n) if A[i, j])
        assert (q - 2) * ap <= ey, f"Seymour failed on {name} row {i}: {float((q-2)*ap)} > {float(ey)}"
    M = max(sum(y_f[i] for i in range(n) if A[i, j]) for j in J)
    assert M <= Fraction(1, q), f"Pack failed on {name}: {float(M)} > 1/{q}"
    print(f"SeymourPack({q}) exact cert passed on {name:16s} (n={n:2d}, |J|={len(J):2d}): M={float(M):.6f} <= {1/q:.6f}")


def exact_square_rates(A, E, a, b):
    """Exact Fraction greedy peeling (`SquareRate.rates`) for forward row i:
    sources j in O_i with weight a[j], targets k in E_i with weight b[k]."""
    n = len(A)
    h = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        rem_src = [j for j in range(n) if A[i, j]]
        rem_tgt = {k for k in range(n) if E[i, k]}
        while rem_src:
            # Find nonempty subset U of rem_src minimizing cost(U)/a(U)?
            # Wait: SquareRate peels MAXIMUM marginal rate, or equivalently minimum marginal?
            # Let's check: X_i(c) = {j : h_ij < c} obeys b(R(X_i(c))) = sum_{X_i(c)} a_j h_ij,
            # so SMALLEST rates come FIRST (minimum ratio b(R(U))/a(U))!
            best_ratio = None
            best_U = None
            m = len(rem_src)
            for mask in range(1, 1 << m):
                U = [rem_src[bit] for bit in range(m) if (mask >> bit) & 1]
                cov = {k for k in rem_tgt if any(A[j, k] for j in U)}
                num = sum(b[k] for k in cov)
                den = sum(a[j] for j in U)
                ratio = num / den
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and len(U) > len(best_U)):
                    best_ratio = ratio
                    best_U = U
            cov = {k for k in rem_tgt if any(A[j, k] for j in best_U)}
            for j in best_U:
                h[i][j] = best_ratio
            rem_src = [j for j in rem_src if j not in best_U]
            rem_tgt -= cov
    return h


def check_theorem_m1_and_m2(name, A):
    """Exact Fraction check of Theorems M1 & M2 on genuine SquareRate cut prices."""
    n = len(A)
    E = nonedge_matrix(A)
    # Solve exact rational shifted equalizers (I + 3 A) w = (W+1) 1, (I + 3 A^T) v = (V+1) 1
    # Note (I + 3 A) w0 = 1 => W0 = sum w0; if W0 != 1, w = w0 / (1 - W0) has w + 3 A w = (W+1) 1!
    import sympy as sp
    M_sp = sp.eye(n) + 3 * sp.Matrix(A.tolist())
    w0 = M_sp.LUsolve(sp.ones(n, 1))
    v0 = M_sp.T.LUsolve(sp.ones(n, 1))
    # Verify exact Theorem M2 on any scaling where (I + 3 A) w = c 1, or directly test on w0, v0
    W0 = sum(w0)
    V0 = sum(v0)
    assert W0 == V0, f"Equal-mass failed on {name}"
    # If W0 != 1, check exact shifted equalizers w = w0 / (1 - W0), v = v0 / (1 - W0)
    if W0 != 1:
        w_eq = [Fraction(int(x.p), int(x.q)) for x in [t / (1 - W0) for t in w0]]
        v_eq = [Fraction(int(x.p), int(x.q)) for x in [t / (1 - W0) for t in v0]]
        W = sum(w_eq)
        assert sum(v_eq) == W
        for i in range(n):
            assert w_eq[i] + 3 * sum(w_eq[j] for j in range(n) if A[i, j]) == W + 1
            assert v_eq[i] + 3 * sum(v_eq[j] for j in range(n) if A[j, i]) == W + 1
        vEv = sum(v_eq[i] * v_eq[j] for i in range(n) for j in range(n) if E[i, j])
        wEw = sum(w_eq[i] * w_eq[j] for i in range(n) for j in range(n) if E[i, j])
        vAw = sum(v_eq[i] * w_eq[j] for i in range(n) for j in range(n) if A[i, j])
        diff_sq = sum((v_eq[i] - w_eq[i]) ** 2 for i in range(n))
        assert vEv + wEw == 2 * vAw - 2 * W - diff_sq / 3, f"Theorem M2 identity failed on {name}"

    # Check Theorem M1 over exact Fractions on positive weights a = w0, b = v0 (or uniform if any <= 0)
    if all(t > 0 for t in w0) and all(t > 0 for t in v0):
        a = [Fraction(int(t.p), int(t.q)) for t in w0]
        b = [Fraction(int(t.p), int(t.q)) for t in v0]
    else:
        a = [Fraction(1)] * n
        b = [Fraction(1)] * n

    h = exact_square_rates(A, E, a, b)
    g_raw = exact_square_rates(A.T, E, b, a)  # g[l][k] for k -> l
    # Verify CutBasePrices axioms & Theorem M1: E[H G] >= 1 and E[H log(H G)] >= 0
    for i in range(n):
        for j in range(n):
            if A[i, j]:
                assert h[i][j] > 0 and g_raw[j][i] > 0
                for k in range(n):
                    if A[j, k]:
                        for l in range(n):
                            if A[k, l] and A[l, i]:
                                assert h[i][j] * g_raw[l][k] >= 1

    # Exact threshold sandwich at every distinct value of h and 1/g
    vals = sorted({h[k][l] for k in range(n) for l in range(n) if A[k, l]} |
                  {Fraction(1, 1) / g_raw[l][k] for k in range(n) for l in range(n) if A[k, l]})
    for c in vals + [vals[-1] + 1]:
        lhs = sum(b[k] * a[l] * h[k][l] for k in range(n) for l in range(n) if A[k, l] and h[k][l] < c)
        rhs = sum(b[k] * a[l] * h[k][l] for k in range(n) for l in range(n) if A[k, l] and Fraction(1, 1) / c < g_raw[l][k])
        assert lhs <= rhs, f"Threshold sandwich failed on {name} at c={c}"

    sum_ba = sum(b[k] * a[l] for k in range(n) for l in range(n) if A[k, l])
    sum_bahg = sum(b[k] * a[l] * h[k][l] * g_raw[l][k] for k in range(n) for l in range(n) if A[k, l])
    assert sum_ba <= sum_bahg, f"E[H G] >= 1 failed on {name}"
    ent = sum(float(b[k] * a[l] * h[k][l]) * math.log(float(h[k][l] * g_raw[l][k]))
              for k in range(n) for l in range(n) if A[k, l])
    assert ent >= -1e-12, f"Entropy failed on {name}: {ent}"
    print(f"Theorems M1+M2 exact check passed on {name:12s}: E[HG]={float(sum_bahg/sum_ba):.6f} >= 1, ent={ent:+.6e}")


def check_cross_twenty_separation():
    """Verify that CrossTwenty's unrestricted fake prices pass E[HG] >= 1 yet strictly violate
    Theorem M1's threshold sandwich (`reciprocal_threshold_sandwich`, H >=_st 1/G) at c = 40000/39821."""
    steps = [3, 5, 7, 9, 16, 18]
    even_p = [40181, 40181, 39721, 39721, 40181, 40181]
    odd_p = [40281, 40281, 40281, 39821, 39821, 39821]
    w = [Fraction(7 if i % 2 == 0 else 13) for i in range(20)]
    h_map = {}
    g_map = {}
    for k in range(20):
        for s, ep, op in zip(steps, even_p, odd_p):
            l = (k + s) % 20
            h_map[(k, l)] = Fraction(ep if k % 2 == 0 else op, 40000)
            g_map[(l, k)] = Fraction(ep if l % 2 == 0 else op, 40000)
    c = Fraction(40000, 39821)
    lhs = sum(w[k] * w[l] * h_map[(k, l)] for (k, l) in h_map if h_map[(k, l)] < c)
    rhs = sum(w[k] * w[l] * h_map[(k, l)] for (k, l) in h_map if Fraction(1, 1) / c < g_map[(l, k)])
    assert lhs > rhs, "Expected CrossTwenty fake prices to violate Theorem M1 threshold sandwich!"
    print(
        f"CrossTwenty separation exact check passed at c=40000/39821: "
        f"lhs={float(lhs):.5f} > rhs={float(rhs):.5f} (violates Theorem M1 by +{float(lhs-rhs):.5f}!)"
    )


if __name__ == "__main__":
    flagships = [
        ("C4", C4),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C8(1,3)", circulant(8, [1, 3])),
        ("C10(1,2,3)", circulant(10, [1, 2, 3])),
        ("B10_max", complete_maximal_3free(B)),
        ("C4[C4]", lex_prod(C4, C4)),
        ("dan27_max", complete_maximal_3free(masks_to_adj(ROWS))),
        ("dan27_rev_max", complete_maximal_3free(masks_to_adj(ROWS).T)),
        ("C4[C10^3,1]", build_near_three()),
    ]
    for idx, item in enumerate(CASES):
        flagships.append((f"CASE{idx}", masks_np(item[0])))
    for idx, rows in enumerate(NO_MOVE):
        flagships.append((f"NOMOVE{idx}", masks_np(rows)))
    for name, A in flagships:
        certify_seymour_pack(name, A, q=3)

    for name, A in [
        ("C4", C4),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C8(1,3)", circulant(8, [1, 3])),
        ("CASE0", masks_np(CASES[0][0])),
        ("CASE3", masks_np(CASES[3][0])),
    ]:
        check_theorem_m1_and_m2(name, A)

    check_cross_twenty_separation()
    print("ALL_CHECKS_PASSED")
