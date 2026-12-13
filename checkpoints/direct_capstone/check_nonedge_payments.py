"""Exact checks of the deletion and nonedge inequalities in PaymentThree.

Run on Colab with NumPy, SciPy and SymPy. HiGHS proposes the vectors. Acceptance
uses only integer arithmetic on all three Bernstein coefficients over the full interval.
"""

from fractions import Fraction
from math import lcm

import numpy as np
import sympy as sym
from scipy.optimize import linprog


PRIME15 = (992, 2141, 2289, 2261, 417, 9984, 2976, 8992, 26112, 29696,
           20490, 432, 2078, 21506, 4110)
CONTROL17 = (106510, 70148, 46592, 102406, 69643, 31, 2465, 65593, 178,
             19648, 2512, 440, 57920, 20224, 3424, 26368, 61444)


def adjacency(rows):
    n = len(rows)
    A = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)
    assert not any(np.linalg.matrix_power(A, k).trace() for k in (1, 2, 3))
    assert (A + A @ A + A.T + np.eye(n, dtype=int) > 0).all()
    return A


def matrices(A, t):
    n = len(A)
    I = np.eye(n, dtype=int)
    H = I + 3 * A - 1
    E = 1 - I - A - A.T
    M = t.denominator * H - t.numerator * (A - A.T)
    S = t.denominator * (1 - I - 3 * E)
    assert np.array_equal(S, M + M.T)
    return M, S


def certify(A, i):
    lo, hi = Fraction(0), Fraction(1)
    n = len(A)
    # Two vector pairs vary affinely from lo to hi. Their products
    # with M have degree at most two. Use all three Bernstein tests.
    def rows(t):
        M, S = matrices(A, t)
        U = np.c_[np.delete(M, i, axis=0), np.zeros((n-1, n), dtype=int)]
        pay = np.c_[-S, M]
        # Additional stress test. The price loses at the restored
        # row by at least (1 - t) / 1000 on the interval before 1.
        miss = np.r_[t.denominator - t.numerator - 1000 * M[i], np.zeros(n, dtype=int)]
        return np.vstack([U, pay, miss])

    L, R = rows(lo), rows(hi)
    Z = np.zeros_like(L)
    C = np.block([[L, Z], [Z, R], [lo.denominator * R, hi.denominator * L]])
    E = np.vstack([np.r_[np.ones(n), np.zeros(n)], np.eye(2*n)[i]]).astype(int)
    B = np.kron(np.eye(2, dtype=int), E)
    cost = np.tile(np.r_[np.zeros(n), np.ones(n)], 2)
    res = linprog(cost, A_ub=C, b_ub=np.zeros(len(C)), A_eq=B, b_eq=[1, 0, 1, 0],
                  bounds=(0, None), method="highs-ds",
                  options={"primal_feasibility_tolerance": 1e-10,
                           "dual_feasibility_tolerance": 1e-10})
    if not res.success:
        return None
    # Rational vertex reconstructed from the numerically active inequalities.
    active = np.vstack([B, np.eye(4*n, dtype=int)[res.x < 1e-10],
                        C[np.abs(C @ res.x) < 1e-10]])
    U = sym.Matrix(active)
    rows_used = U.T.rref()[1]
    if len(rows_used) != 4*n:
        return None
    basis = U[list(rows_used), :]
    rhs = sym.Matrix([int(k in (0, 2)) for k in rows_used])
    q = basis.inv() * rhs
    den = lcm(*(int(a.q) for a in q))
    X = np.array([int(a * den) for a in q], dtype=object)
    if min(X) < 0 or list(B @ X) != [den, 0, den, 0] or max(C @ X) > 0:
        return None
    return Fraction(int(cost.astype(int) @ X), den)


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for rows in (PRIME15, CONTROL17):
        A = adjacency(rows)
        masses = [certify(A, i) for i in range(len(A))]
        if None in masses:
            raise ArithmeticError((len(A), masses.index(None)))
        print(len(A), "affine pairs. Largest sum of endpoint masses", max(masses))


if __name__ == "__main__":
    check()
