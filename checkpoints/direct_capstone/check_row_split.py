"""Exact dual certificates for singleton blocks in RowSplit.

Run on Colab with NumPy, SciPy and SymPy. HiGHS selects supports.
Only integer checks on nonnegative coefficients decide acceptance.
"""
from fractions import Fraction
from math import isqrt, lcm

import numpy as np
import scipy.optimize as opt
import scipy.sparse as sp
from sympy.polys.matrices import DomainMatrix


PRIME15 = (992, 2141, 2289, 2261, 417, 9984, 2976, 8992, 26112, 29696,
           20490, 432, 2078, 21506, 4110)
PRIME17 = (106510, 111108, 46592, 102406, 69643, 31, 2465, 65593, 176,
           19904, 2512, 440, 57920, 20224, 3424, 26368, 61444)
SKEW30 = (545542402, 143032580, 503480328, 905990145, 572993580, 604816716,
          420529027, 448927763, 17072132, 843059353, 420794822, 851964217,
          2097154, 539252067, 1048578, 301990408, 908916073, 33652744, 557060,
          1041289932, 448959126, 671400294, 581316915, 426036, 446091932,
          536883201, 838881473, 302155784, 37752833, 17666)


def equations(A, i, rate):
    n = len(A)
    H = 3*A + np.eye(n, dtype=int) - 1
    F = H - A + A.T
    if isinstance(rate, Fraction):
        num, den = rate.numerator, rate.denominator
    else:
        assert rate.shape == (n,) and np.issubdtype(rate.dtype, np.integer)
        assert min(rate) >= 0 and rate[i] == 1
        num, den = rate[:, None], 1
    G = den * F - num * H[i]
    C = den * H - num * H[i]
    # The common inequalities are Lx <= 0. At row j attach either
    # -G[j] or the three inequalities C[j], -C[j], F[j].
    L = np.vstack([G, F[i], -np.eye(n, dtype=int), -H[i]])
    others = [j for j in range(n) if j != i]
    Y = [sp.csc_matrix(np.vstack([L, -G[j]]).T) for j in others]
    Z = [sp.csc_matrix(np.vstack([L, C[j], -C[j], F[j]]).T) for j in others]
    # The first block gives the sum of the scores. Every remaining
    # block equates the two representations of a single score.
    M = sp.bmat([[L.T, sp.hstack(Y), None],
                 [None, sp.block_diag(Y), -sp.block_diag(Z)]], format="csc")
    b = np.r_[H[i], np.zeros(n*(n-1), dtype=int)]
    assert np.issubdtype(M.dtype, np.integer)
    return M, b


def verified(M, b, ids, values, den):
    if den <= 0 or len(ids) != len(values) or min(values) < 0:
        return False
    residual = [-int(x)*den for x in b]
    for k, d in zip(ids, values):
        for j in range(M.indptr[k], M.indptr[k+1]):
            residual[M.indices[j]] += d * int(M.data[j])
    return not any(residual)


def prove(A, i, rate):
    M, b = equations(A, i, rate)
    return certify(M, b, (len(A), i))


def certify(M, b, label):
    res = opt.linprog(np.ones(M.shape[1]), A_eq=M, b_eq=b,
                      options={"primal_feasibility_tolerance": 1e-9,
                               "dual_feasibility_tolerance": 1e-9})
    if not res.success:
        raise ArithmeticError((label, res.message))
    ids = np.flatnonzero(res.x > 1e-10)
    for bound in (1000, 100000, 10000000):
        v = [Fraction(float(res.x[k])).limit_denominator(bound) for k in ids]
        den = lcm(*(p.denominator for p in v))
        values = [int(p*den) for p in v]
        if verified(M, b, ids, values, den):
            return len(values)
    # Recover larger rational solutions by fraction-free elimination.
    B = np.column_stack((M[:, ids].toarray(), b))
    exact = DomainMatrix.from_list_sympy(*B.shape, B.tolist()).to_sparse()
    reduced, den, piv = exact.rref_den()
    if tuple(piv) != tuple(range(len(ids))):
        raise ArithmeticError((label, "basis"))
    values = [int(reduced.rep[j].get(len(ids), 0)) for j in range(len(ids))]
    den = int(den)
    if den < 0:
        den, values = -den, [-v for v in values]
    if not verified(M, b, ids, values, den):
        raise ArithmeticError((label, "not certified"))
    return len(values)


def primal(M, b, extra=None):
    # x is the first block. Other blocks are the negatives of the
    # shifted pieces. Transposing the certificate equations checks
    # membership in every branch, independently at the same x.
    n = isqrt(len(b))
    target = [b] if extra is None else [b, extra]
    rhs = [1] if extra is None else [1, 0]
    sol = opt.linprog(np.r_[np.ones(n), np.zeros(n*n-n)], A_ub=M.T,
                      b_ub=np.zeros(M.shape[1]), A_eq=target, b_eq=rhs,
                      bounds=(None, None))
    assert sol.success
    active = M.T[np.abs(M.T @ sol.x) < 1e-9].toarray()
    if extra is not None:
        active = np.vstack([active, extra])
    L = DomainMatrix.from_list_sympy(*active.shape, active.tolist()).to_sparse()
    N = L.nullspace()
    assert N.shape == (1, n*n)
    q = np.array([int(v) for v in N.to_Matrix()], dtype=object)
    if b @ q < 0:
        q = -q
    assert b @ q > 0 and max(M.T.toarray() @ q) <= 0
    if extra is not None:
        assert extra @ q == 0


def check_obstruction(A):
    primal(*equations(A, 0, Fraction(1, 2)))
    print("15-vertex pivot 0 survives rate 1/2", flush=True)


def check_shares(A):
    # Compare the shifted share at row 1, keeping the pivot at 0.
    n = len(A)
    I = np.eye(n, dtype=int)
    for j in (4, 1):
        r = I[0] + 2*I[j]
        M, b = equations(A, 0, r)
        # b.q is the pivot level. The second block is minus the
        # shifted piece for row 1, so c.q is its pivot level.
        c = np.zeros_like(b)
        c[n:2*n] = -b[:n]
        # First prove individual feasibility with share 1 or 0.
        primal(M, b, c - b if j == 4 else c)
        # Bound every possible share using a nonnegative combination
        # of inequalities. The first demand forces 2 b.q <= 5 c.q.
        # The second demand forces c.q <= 0.
        count = certify(M, 2*b - 5*c if j == 4 else c, ("share", j))
        print("Demand e0 + 2 e" + str(j), "certified with", count,
              "multipliers", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for rows, rate in ((PRIME15, Fraction(0)), (PRIME17, Fraction(1, 2)),
                       (SKEW30, Fraction(1, 2))):
        n = len(rows)
        A = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)
        assert not any(np.linalg.matrix_power(A, k).trace() for k in (1, 2, 3))
        assert (A + A @ A + A.T + np.eye(n, dtype=int) > 0).all()
        if rows == PRIME15:
            check_obstruction(A)
            check_shares(A)
        if rows == SKEW30:
            x = np.r_[np.ones(4, dtype=int), np.zeros(26, dtype=int)]
            H = 3*A + np.eye(n, dtype=int) - 1
            assert not any((H - A + A.T) @ x) and (H @ x)[4] == 2
            print("30-vertex pivot 4 survives rate 0", flush=True)
        counts = [prove(A, i, rate) for i in range(n)]
        print(n, "pivots certified at rate", rate, "largest support", max(counts),
              flush=True)


if __name__ == "__main__":
    main()
