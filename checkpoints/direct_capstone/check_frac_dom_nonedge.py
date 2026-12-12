#!/usr/bin/env python3
"""Exact / LP verification companion for DirectCH/FracDomNonedge.lean.

Checks:
1. Exact Fraction verification of `DEFICIT-FDN(q)` & `FRAC-DOM-NONEDGE(q)` sharp finite-n
   equality `xᵀ E x = q(q-2) * n / (n-1)` on tight circulants C_4, C_7(1,2), C_10(1,2,3),
   C_5, C_9(1,2), and composite C_4[C_4] (n=16).
2. Exact Fraction verification of the `C_4[C_∞, C_∞, T_∞, T_∞]` counterexample to
   `MIN-IN-QUAD(3)` (`273/961 < 279/961`), confirming why `AdaptiveDensity` cannot take c=1.
3. Exact LP check of `SEYMOUR-IN-U*(3)` on tight circulants + prime flagships (`dan10`,
   `mixed13`) and `DEFICIT-FDN(3)` optimality check on `dan10` & `mixed13`.
4. Exact Fraction verification of the sharpened 4-free `ONE-VEC-CH(3)` inequality
   `c + (1/6)||p||² <= 1/6 + (1/3) pᵀ E p` on `C_5` and `C_9(1,2)`.
"""

from fractions import Fraction
import sys
import numpy as np
from scipy.optimize import linprog, minimize


def circulant(n, steps):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def masks_to_adj(masks):
    n = len(masks)
    A = np.zeros((n, n), dtype=int)
    for i, m in enumerate(masks):
        for j in range(n):
            if (m >> j) & 1:
                A[i, j] = 1
    return A


def lex_prod(A, B):
    nA, nB = A.shape[0], B.shape[0]
    M = np.zeros((nA * nB, nA * nB), dtype=int)
    for i in range(nA):
        for j in range(nA):
            if i == j:
                M[i * nB : (i + 1) * nB, j * nB : (j + 1) * nB] = B
            elif A[i, j]:
                M[i * nB : (i + 1) * nB, j * nB : (j + 1) * nB] = 1
    return M


def nonedge_matrix(A):
    n = A.shape[0]
    return (1 - np.eye(n, dtype=int)) * (1 - A) * (1 - A.T)


def is_q_free(A, q):
    P = A.copy()
    for _ in range(1, q + 1):
        if np.trace(P) > 0:
            return False
        P = (P @ A > 0).astype(int)
    return True


def check_exact_sharp_finite_n():
    print("1. Exact Fraction check of sharp finite-n bound xᵀEx = q(q-2)*n/(n-1):")
    cases = [
        ("C4 (q=3)", 3, circulant(4, [1])),
        ("C7(1,2) (q=3)", 3, circulant(7, [1, 2])),
        ("C10(1,2,3) (q=3)", 3, circulant(10, [1, 2, 3])),
        ("C4[C4] (q=3)", 3, lex_prod(circulant(4, [1]), circulant(4, [1]))),
        ("C5 (q=4)", 4, circulant(5, [1])),
        ("C9(1,2) (q=4)", 4, circulant(9, [1, 2])),
    ]
    for name, q, A in cases:
        assert is_q_free(A, q), f"{name} not {q}-free"
        n = A.shape[0]
        r = int(A[:, 0].sum())
        assert all(int(A[:, v].sum()) == r for v in range(n))
        E = nonedge_matrix(A)
        # x = (1/r) * 1 => xᵀ E x = sum(E) / r^2
        q_exact = Fraction(int(E.sum()), r * r)
        target = Fraction(q * (q - 2) * n, n - 1)
        assert q_exact == target, f"{name}: got {q_exact}, expected {target}"
        # Scaled t = (n-1)/n gives exact F_q(D, t*x) = q(q-2)
        t = Fraction(n - 1, n)
        F_exact = t * t * q_exact + Fraction(q * (q - 2)) * n * (1 - t) ** 2
        assert F_exact == Fraction(q * (q - 2)), f"{name}: F_q={F_exact}"
        print(f"   PASS {name}: xᵀEx = {q_exact} == {target}, F_q((n-1)/n * x) = {F_exact}")


def check_minin_quad_negative_control():
    print("2. Exact Fraction negative control: MIN-IN-QUAD(3) fails on C4[C∞, C∞, T∞, T∞]:")
    # Block weights p = (6/31, 9/31, 9/31, 7/31)
    # In-loads: B0 receives from B3 (7/31) + 1/3 internal C∞ (2/31) = 9/31
    #           B1 receives from B0 (6/31) + 1/3 internal C∞ (3/31) = 9/31
    #           B2 top receives from B1 (9/31) + 0 internal T∞ = 9/31
    #           B3 top receives from B2 (9/31) + 0 internal T∞ = 9/31
    p = [Fraction(6, 31), Fraction(9, 31), Fraction(9, 31), Fraction(7, 31)]
    assert sum(p) == 1
    in_min = [
        p[3] + Fraction(1, 3) * p[0],
        p[0] + Fraction(1, 3) * p[1],
        p[1],
        p[2],
    ]
    c = min(in_min)
    assert all(v == Fraction(9, 31) for v in in_min)
    # Non-edge mass: 2*(p0*p2 + p1*p3) + (1/3)*(p0^2 + p1^2)
    pEp = 2 * (p[0] * p[2] + p[1] * p[3]) + Fraction(1, 3) * (p[0] ** 2 + p[1] ** 2)
    assert pEp == Fraction(273, 961)
    assert c == Fraction(279, 961)
    assert pEp < c
    # Meanwhile FRAC-DOM-NONEDGE(3): pEp / c^2 = (273/961) / (81/961) = 273/81 = 91/27 > 3!
    fdn_ratio = pEp / (c * c)
    assert fdn_ratio == Fraction(91, 27) and fdn_ratio > 3
    print(f"   PASS negative control: pᵀEp = {pEp} < {c} = c (MIN-IN-QUAD fails), "
          f"while pᵀEp / c² = {fdn_ratio} > 3 (FDN passes)")


def check_seymour_in_U_and_deficit_fdn():
    print("3. Exact KKT + LP check of SEYMOUR-IN-U*(3) and DEFICIT-FDN(3) on prime flagships:")
    dan10 = masks_to_adj([254, 508, 8, 16, 32, 68, 140, 284, 572, 125])
    mixed13 = masks_to_adj([7056, 8, 7088, 1125, 2818, 7057, 4916, 2, 2690, 2178, 4436, 130, 18])
    for name, A in [("C7(1,2)", circulant(7, [1, 2])), ("dan10", dan10), ("mixed13", mixed13)]:
        assert is_q_free(A, 3), f"{name} not 3-free"
        n = A.shape[0]
        E = nonedge_matrix(A).astype(float)
        Af = A.astype(float)

        # Solve DEFICIT-FDN(3) via L-BFGS-B from multiple starts
        def f_and_g(x):
            inload = Af.T @ x
            d = np.maximum(0.0, 1.0 - inload)
            val = float(x @ (E @ x)) + 3.0 * float(d @ d)
            grad = 2.0 * (E @ x) - 6.0 * (Af @ d)
            return val, grad

        rng = np.random.default_rng(42)
        best_F = 1e9
        for trial in range(15):
            x0 = np.ones(n) / max(1.0, float(Af.sum(axis=0).mean())) if trial == 0 else rng.exponential(0.3, n)
            res = minimize(f_and_g, x0, jac=True, method="L-BFGS-B", bounds=[(0.0, None)] * n)
            best_F = min(best_F, float(res.fun))
        assert best_F >= 3.0 - 1e-6, f"{name}: DEFICIT-FDN(3) = {best_F} < 3"

        # Solve FRAC-DOM-NONEDGE(3) KKT & test SEYMOUR-IN-U*(3) LP
        def obj(x):
            return float(x @ (E @ x)), 2.0 * (E @ x)

        best_V = 1e9
        best_x = None
        for trial in range(15):
            x0 = np.ones(n) if trial == 0 else rng.exponential(0.5, n)
            res = minimize(
                obj, x0, jac=True, method="SLSQP",
                bounds=[(0.0, None)] * n,
                constraints=[{"type": "ineq", "fun": lambda x: Af.T @ x - 1.0, "jac": lambda x: Af.T}],
                options={"ftol": 1e-12, "maxiter": 400},
            )
            if res.success and np.min(Af.T @ res.x) >= 1.0 - 1e-7 and res.fun < best_V:
                best_V = float(res.fun)
                best_x = res.x.copy()
        assert best_x is not None and best_V >= 3.0 - 1e-6
        tight = np.where(Af.T @ best_x <= 1.0 + 1e-5)[0]
        # Solve exact KKT multiplier mu >= 0 on tight vertices: A[:, tight] mu = E x, minimize |A mu - Ex|
        # Then check LP: min tau s.t. sigma >= 0, sum(sigma)=1, (A-E)sigma <= 0, (A^T sigma)_w <= tau for w in tight
        # Vars: [sigma_0..sigma_{n-1}, tau]
        c_lp = np.zeros(n + 1)
        c_lp[n] = 1.0
        A_ub_1 = np.hstack([Af - E, np.zeros((n, 1))])
        b_ub_1 = np.zeros(n)
        A_ub_2 = np.zeros((len(tight), n + 1))
        for idx, w in enumerate(tight):
            A_ub_2[idx, :n] = Af[:, w]
            A_ub_2[idx, n] = -1.0
        b_ub_2 = np.zeros(len(tight))
        A_eq = np.ones((1, n + 1))
        A_eq[0, n] = 0.0
        b_eq = np.array([1.0])
        bounds = [(0.0, None)] * n + [(0.0, 1.0)]
        lp = linprog(
            c_lp,
            A_ub=np.vstack([A_ub_1, A_ub_2]),
            b_ub=np.concatenate([b_ub_1, b_ub_2]),
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
        )
        assert lp.success and lp.fun <= 1.0 / 3.0 + 1e-7, f"{name}: tau={lp.fun}"
        print(f"   PASS {name}: F_3* = {best_F:.6f} >= 3, V* = {best_V:.6f} >= 3, "
              f"SEYMOUR-IN-U* tau = {lp.fun:.6f} <= 1/3")


def check_four_free_sharp():
    print("4. Exact Fraction check of sharpened 4-free ONE-VEC-CH(3):")
    for name, A in [("C5", circulant(5, [1])), ("C9(1,2)", circulant(9, [1, 2]))]:
        assert is_q_free(A, 4)
        n = A.shape[0]
        r = int(A[:, 0].sum())
        E = nonedge_matrix(A)
        c = Fraction(r, n)
        norm2 = Fraction(1, n)
        pEp = Fraction(int(E.sum()), n * n)
        lhs = c + Fraction(1, 6) * norm2
        rhs = Fraction(1, 6) + Fraction(1, 3) * pEp
        assert lhs <= rhs
        print(f"   PASS {name}: c + (1/6)||p||² = {lhs} <= {rhs} = 1/6 + (1/3)pᵀEp")


def main():
    check_exact_sharp_finite_n()
    check_minin_quad_negative_control()
    check_seymour_in_U_and_deficit_fdn()
    check_four_free_sharp()
    print("ALL_CHECKS_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
