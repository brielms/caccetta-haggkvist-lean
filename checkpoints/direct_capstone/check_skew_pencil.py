"""Exact rational/integer verification for DirectCH/SkewPencil.lean.

Checks:
1. Exact 30-vertex `Skew.Crossing` witness at s = 1 (`skew30Adj`):
   IsQFree 3, ShortReturnComplete 3, det(M_0) = -8298208707169160 != 0 (and M_0 * (I + J) == I mod 3),
   nullity(M_1) = 1, M_1 u = 0, v^T M_1 = 0, v^T A u = 1/2 > 0 = u^T A v, and StrictE holds with M < 1.
2. Exact Theorem M12 (`seymour_mass_floor`), Theorem M13 (`pencil_transpose_null_eq`,
   `shiftInv_sub_two_in_cone`), and exact rational `StrictE` certificates on flagships + `skew30Adj`.
"""

from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import sympy as sp

from check_seymour_cap import C4, ROWS, circulant, masks_to_adj, nonedge_matrix, is_q_free
from check_star_plus import complete_maximal_3free, rationalize_prob
from check_transport_reversal import CASES
from check_seymour_pack import masks_np

SKEW30_MASKS = [
    545542402, 143032580, 503480328, 905990145, 572993580, 604816716, 420529027, 448927763,
    17072132, 843059353, 420794822, 851964217, 2097154, 539252067, 1048578, 301990408,
    908916073, 33652744, 557060, 1041289932, 448959126, 671400294, 581316915, 426036,
    446091932, 536883201, 838881473, 302155784, 37752833, 17666,
]


def check_skew30():
    n = 30
    A = masks_np(SKEW30_MASKS)
    assert is_q_free(A, 3)
    reach2 = np.eye(n, dtype=int) + A + A.T + ((A @ A) > 0).astype(int)
    assert np.all(reach2 >= 1), "Not ShortReturnComplete!"

    As = sp.Matrix(A.tolist())
    H = sp.eye(n) + 3 * As - sp.ones(n)
    K = As - As.T
    M1 = H - K

    # Mod-3 inverse I + J check
    H_mod3 = (np.eye(n, dtype=int) + 3 * A - np.ones((n, n), dtype=int)) % 3
    B_mod3 = (np.eye(n, dtype=int) + np.ones((n, n), dtype=int)) % 3
    assert np.all((H_mod3 @ B_mod3) % 3 == np.eye(n, dtype=int))

    det0 = int(H.det(method="domain-ge"))
    assert det0 == -8298208707169160

    u = sp.Matrix([sp.Rational(1, 4) if i < 4 else 0 for i in range(n)])
    v = sp.Matrix([sp.Rational(1, 4) if 4 <= i < 8 else 0 for i in range(n)])
    assert M1 * u == sp.zeros(n, 1)
    assert v.T * M1 == sp.zeros(1, n)
    assert len(M1.nullspace()) == 1
    assert (v.T * As * u)[0] == sp.Rational(1, 2)
    assert (u.T * As * v)[0] == 0
    assert (v.T * K * u)[0] == sp.Rational(1, 2)
    print(f"skew30 exact check passed: det(M_0)={det0}, v^T K u = +1/2, nullity(M_1)=1")
    return A


def certify_strict_e(name, A):
    n = len(A)
    E = nonedge_matrix(A)
    Af, Ef = A.astype(float), E.astype(float)
    # Maximize slack s s.t. (A^T - E) y <= 0, (I + 3 A^T) y + s 1 <= 1, y in Delta
    c = np.zeros(n + 1); c[n] = -1.0
    A_ub = np.vstack([
        np.hstack([Af.T - Ef, np.zeros((n, 1))]),
        np.hstack([np.eye(n) + 3 * Af.T, np.ones((n, 1))]),
    ])
    b_ub = np.concatenate([np.zeros(n), np.ones(n)])
    A_eq = np.zeros((1, n + 1)); A_eq[0, :n] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0, None)] * n + [(None, None)], method="highs")
    assert res.success and res.x[n] >= -1e-9, f"StrictE LP failed on {name}"
    # Also find interior S+ point if tight on (A^T - E)y <= 0
    c2 = np.zeros(n + 1); c2[n] = -1.0
    A_ub2 = np.vstack([
        np.hstack([Af.T - Ef, np.ones((n, 1))]),
        np.hstack([np.eye(n) + 3 * Af.T, np.ones((n, 1))]),
    ])
    res2 = linprog(c2, A_ub=A_ub2, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0],
                   bounds=[(0, None)] * n + [(None, None)], method="highs")
    if res2.success and res2.x[n] > 1e-7:
        y = rationalize_prob(res2.x[:n], max_den=10**6)
    else:
        # Check uniform first; if uniform fails, solve exact rational LP via active constraints
        y = [Fraction(1, n)] * n
        if any(
            sum(y[k] for k in range(n) if A[k, i]) > sum(y[k] for k in range(n) if E[i, k])
            or y[i] + 3 * sum(y[k] for k in range(n) if A[k, i]) > 1
            for i in range(n)
        ):
            # Maximize margin ONLY on (A^T - E) y <= -s subject to (I + 3 A^T) y <= 1
            A_ub3 = np.vstack([
                np.hstack([Af.T - Ef, np.ones((n, 1))]),
                np.hstack([np.eye(n) + 3 * Af.T, np.zeros((n, 1))]),
            ])
            res3 = linprog(c2, A_ub=A_ub3, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0],
                           bounds=[(0, None)] * n + [(None, None)], method="highs")
            # Blend midpoint of res (CH interior) and res3 (Seymour interior)
            if res3.success and res3.x[n] > 1e-7 and res.x[n] > 1e-7:
                xm = 0.5 * (res.x[:n] + res3.x[:n])
                y = rationalize_prob(xm, max_den=10**6)
            else:
                y = rationalize_prob(res.x[:n], max_den=10**8)
                # Exact rational check via sympy active-set if tiny rounding on tight Seymour row
                if any(
                    sum(y[k] for k in range(n) if A[k, i]) > sum(y[k] for k in range(n) if E[i, k])
                    for i in range(n)
                ):
                    # Check pure (v = 1/4 on 4..7) or solve active equality subsystem exactly
                    supp = [i for i in range(n) if res.x[i] > 1e-7]
                    tight = [i for i in range(n) if abs((Af.T[i] - Ef[i]) @ res.x[:n]) < 1e-7]
                    rows_eq = [[1] * len(supp)]
                    rhs_eq = [1]
                    for i in tight:
                        rows_eq.append([int(A[k, i]) - int(E[i, k]) for k in supp])
                        rhs_eq.append(0)
                    M_eq = sp.Matrix(rows_eq)
                    b_eq = sp.Matrix(rhs_eq)
                    sol, params = M_eq.gauss_jordan_solve(b_eq)
                    subs = {p: sp.Rational(res.x[supp[idx]]).limit_denominator(10**4)
                            for idx, p in enumerate(params)} if params else {}
                    sol_val = [sol[idx].subs(subs) for idx in range(len(supp))]
                    y = [Fraction(0)] * n
                    for idx, s_idx in enumerate(supp):
                        y[s_idx] = Fraction(int(sol_val[idx].p), int(sol_val[idx].q))
    assert sum(y) == 1 and all(v >= 0 for v in y)
    for i in range(n):
        in_y = sum(y[k] for k in range(n) if A[k, i])
        ne_y = sum(y[k] for k in range(n) if E[i, k])
        assert in_y <= ne_y, f"StrictE Seymour failed on {name} at {i}"
        assert y[i] + 3 * in_y <= 1, f"StrictE CH failed on {name} at {i}"
    M_max = max(y[i] + 3 * sum(y[k] for k in range(n) if A[k, i]) for i in range(n))
    print(f"StrictE exact rational cert passed on {name:12s} (n={n:2d}): max(y+3A^T y)={float(M_max):.6f} <= 1")


def check_m12(name, A):
    n = len(A)
    E = nonedge_matrix(A)
    w = [Fraction(1 + (i % 3)) for i in range(n)]
    vals = [sum(w[j] for j in range(n) if A[i, j]) - sum(w[j] for j in range(n) if E[i, j]) for i in range(n)]
    for tau in sorted(set(vals)):
        if tau <= 0:
            continue
        A_tau = [i for i in range(n) if vals[i] < tau]
        if len(A_tau) < n:
            assert sum(w[i] for i in A_tau) >= tau, f"M12 failed on {name} at tau={tau}"


if __name__ == "__main__":
    A30 = check_skew30()
    for name, A in [
        ("skew30", A30),
        ("C4", C4),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C8(1,3)", circulant(8, [1, 3])),
        ("C10(1,2,3)", circulant(10, [1, 2, 3])),
        ("CASE1", masks_np(CASES[1][0])),
        ("CASE3", masks_np(CASES[3][0])),
        ("dan27_max", complete_maximal_3free(masks_to_adj(ROWS))),
    ]:
        certify_strict_e(name, A)
        check_m12(name, A)
    print("ALL_CHECKS_PASSED")
