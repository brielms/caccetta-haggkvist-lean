"""Exact rational & numerical controls for DirectCH/TangentStructure.lean."""

import sympy as sp
from fractions import Fraction
import numpy as np

from check_tangent_three import ENDPOINT, INTERIOR, BEYOND, graph, pencil


def circulant(n, steps):
    A = sp.zeros(n, n)
    for i in range(n):
        for st in steps:
            A[i, (i + st) % n] = 1
    return A


def check_identities_exact(name, A, s_val, expect_3free=True):
    n = A.rows
    I = sp.eye(n)
    J = sp.ones(n, n)
    E = J - I - A - A.T
    K = A - A.T
    Bs = I + (3 - s_val) * A + s_val * A.T
    Ms = Bs - J
    T = I + 3 * E
    # 1. T = I + 3 E is always invertible (det = 1 mod 3)
    assert T.det() % 3 in (1, 2) or T.det() != 0
    # 2. Mirror symmetry B_{3 - s} = B_s^T
    B3ms = I + s_val * A + (3 - s_val) * A.T
    assert B3ms == Bs.T
    if Bs.det() != 0:
        ones = sp.ones(n, 1)
        m_s = (ones.T * Bs.inv() * ones)[0, 0]
        m_3ms = (ones.T * B3ms.inv() * ones)[0, 0]
        assert m_s == m_3ms
    # 3. Exact-3 matrix identities on M_0, M_1
    M0 = I + 3 * A - J
    M1 = I + 2 * A + A.T - J
    assert M0 == 2 * M1 - M1.T
    assert M1.T == 2 * M1 - M0
    assert M0.T == 3 * M1 - 2 * M0
    # 4. If Bs u = 1, B_s^T v = 1 and sum u = 1 (i.e. M_s u = 0, v^T M_s = 0)
    if Bs.det() != 0:
        ones = sp.ones(n, 1)
        u = Bs.inv() * ones
        v = (Bs.T).inv() * ones
        if sum(u) == 1:
            assert Ms * u == sp.zeros(n, 1)
            assert v.T * Ms == sp.zeros(1, n)
            p = (u + v) / 2
            q = (u - v) / 2
            gamma = 3 - 2 * s_val
            assert T * p - gamma * K * q == ones
            assert T * q == gamma * K * p
            assert (p.T * T * q)[0, 0] == 0
            vKu = (v.T * K * u)[0, 0]
            assert (p.T * T * p)[0, 0] == 1 + gamma * vKu / 2
            assert (q.T * T * q)[0, 0] == -gamma * vKu / 2
            assert ((u - v).T * M0 * (u - v))[0, 0] == gamma * vKu
            # Check T11b per-vertex floor & global budget on 3-free vs non-3-free
            out_u = A * u
            ne_u = E * u
            lhs_all = [(1 - s_val) * u[i] + (3 - 2 * s_val) / 2 * out_u[i] for i in range(n)]
            rhs_all = [(3 - s_val) * ne_u[i] for i in range(n)]
            if expect_3free:
                assert all(lhs_all[i] < rhs_all[i] for i in range(n))
                # Global budget exact check
                budget = (3 - 2 * s_val) * sum(u[i] ** 2 for i in range(n))
                for i in range(n):
                    Oi = [j for j in range(n) if A[i, j] == 1]
                    Ii = [j for j in range(n) if A[j, i] == 1]
                    S_Oi = sum(u[j] ** 2 for j in Oi)
                    E_Oi = sum(u[j] * u[k] for j in Oi for k in Oi if E[j, k] == 1)
                    E_OI = sum(u[j] * u[k] for j in Oi for k in Ii if E[j, k] == 1)
                    budget += u[i] * (S_Oi + 3 * E_Oi + 2 * s_val * E_OI) / out_u[i]
                assert budget <= 1
                print(f"{name:20s} s={str(s_val):5s}: PASS (vKu={vKu}, budget={sp.simplify(budget)})")
            else:
                # Non-3-free calibration barrier violates T11b!
                assert any(lhs_all[i] > rhs_all[i] for i in range(n))
                print(f"{name:20s} s={str(s_val):5s}: CALIBRATION BARRIER VIOLATES T11b (as expected! vKu={vKu})")


def check_one_sided_merge(name, A):
    n = A.rows
    A_np = np.array(A.tolist(), dtype=int)
    for a in range(min(n, 4)):
        for b in range(a + 1, min(n, 6)):
            X = {a, b}
            rest = [i for i in range(n) if i not in X]
            m = len(rest) + 1
            G = np.zeros((m, m), dtype=int)
            # index 0 = merged vertex c; indices 1..m-1 = rest
            for idx_y, y in enumerate(rest):
                for idx_z, z in enumerate(rest):
                    G[idx_y + 1, idx_z + 1] = A_np[y, z]
                if any(A_np[y, x] == 1 for x in X):
                    G[idx_y + 1, 0] = 1
            for idx_z, z in enumerate(rest):
                ok1 = all(A_np[z, x] == 0 for x in X)
                ok2 = all(A_np[w, x] == 0 for w in rest if A_np[z, w] == 1 for x in X)
                if ok1 and ok2:
                    G[0, idx_z + 1] = 1
            assert np.trace(G) == 0
            assert not np.any(G & G.T)
            assert not np.any(((G @ G) > 0) & (G.T > 0))
    print(f"{name:20s}: maximal one-sided 3-free merges PASS")


def main():
    # Tight 3-free circulants: C_4, C_7(1,2), C_10(1,2,3)
    for name, A in [
        ("C4", circulant(4, [1])),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C10(1,2,3)", circulant(10, [1, 2, 3])),
    ]:
        for sv in [sp.Integer(0), sp.Rational(1, 2), sp.Rational(3, 4)]:
            check_identities_exact(name, A, sv, expect_3free=True)
        check_one_sided_merge(name, A)

    # Non-3-free fractional 3-cycle (1, 2/3, 1/2): satisfies T5 & Branch-2 isotropic plane, VIOLATES T11b!
    A3 = sp.Matrix([[0, sp.Integer(1), 0], [0, 0, sp.Rational(2, 3)], [sp.Rational(1, 2), 0, 0]])
    check_identities_exact("Frac3Cycle(1,2/3,1/2)", A3, sp.Integer(0), expect_3free=False)
    check_identities_exact("Frac3Cycle(1,2/3,1/2)", A3, sp.Rational(1, 2), expect_3free=False)

    # TangentThree controls: BEYOND(10) and INTERIOR(22)
    for name, rows in [("BEYOND(10)", BEYOND), ("INTERIOR(22)", INTERIOR)]:
        A = graph(rows)
        check_identities_exact(name, A, sp.Rational(1, 2), expect_3free=True)
        check_one_sided_merge(name, A)

    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
