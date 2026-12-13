"""Bracket the limiting simultaneous price ratio with exact rational certificates.

Run with assertions enabled on Colab. The conic solver only proposes
prices and endpoint weights. All reported bounds use rational checks.
"""

import warnings
from fractions import Fraction as Q

import cvxpy as cp
import numpy as np
import scipy.sparse as sparse
import sympy as sp

from check_transport_iteration import quote, root_bound
from check_transport_flow import CASES, NO_MOVE, data, graph, interval, subst


def bracket(A, q, radius=0):
    w, _, s = data(A, q)
    w, s = list(map(Q, w)), list(map(Q, s))
    n = len(w)
    assert not radius or q == 3
    s = [z+radius for z in s]
    arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
    m = len(arcs)
    # Two prices per arc per separation, ordered by separation and side.
    groups = []
    ends = [[], []]
    loads = sparse.lil_matrix((2*n, 2*m*(q-2)))
    for t in range(1, q-1):
        B, C = A**t, A**(q-1-t)
        off = 2*m*(t-1)
        R = {}
        for e, (i, j) in enumerate(arcs):
            loads[i, off+e] = float(w[j]/s[i])
            loads[n+j, off+m+e] = float(w[i]/s[j])
            R[e] = set()
            for z, (k, l) in enumerate(arcs):
                if B[j, k] and C[l, i]:
                    ends[0].append(off+e)
                    ends[1].append(off+m+z)
                    R[e].add(z)
        assert all(R.values()) and set.union(*R.values()) == set(range(m))
        groups.append(R)
    h = cp.Variable(loads.shape[1], nonneg=True)
    v = cp.Variable()
    p, r = h[np.array(ends[0])], h[np.array(ends[1])]
    cost = loads.tocsr() @ h
    constraints = []
    if radius:
        outer = cp.Variable(2, nonneg=True)
        constraints.append(cp.SOC(outer[0]+outer[1], cp.hstack([2., outer[0]-outer[1]])))
        coef = np.array([float(radius/si) for si in s])
        cost = cost+cp.hstack([coef*outer[0], coef*outer[1]])
    cap = cost <= v
    cone = cp.SOC(p+r, cp.vstack([2*np.ones(len(ends[0])), p-r]), axis=0)
    prob = cp.Problem(cp.Minimize(v), [cap, cone]+constraints)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        prob.solve(solver="CLARABEL", tol_gap_abs=1e-9, tol_gap_rel=1e-9)
    assert h.value is not None and cap.dual_value is not None
    scale = 10**12
    prices = [Q(max(1, round(float(z)*scale)), scale) for z in h.value]
    weights = [max(1, round(float(z)*scale)) for z in cap.dual_value]
    high = [Q(0)]*(2*n)
    low = Q(0)
    for t, R in enumerate(groups):
        y = prices[2*m*t:2*m*t+m]
        z = [Q(0)]*m
        for e in R:
            for j in R[e]:
                z[j] = max(z[j], 1/y[e])
        assert all(y[e]*z[j] >= 1 for e in R for j in R[e])
        c, d = {}, {}
        for e, (i, j) in enumerate(arcs):
            high[i] += y[e]*w[j]/s[i]
            high[n+j] += z[e]*w[i]/s[j]
            c[e] = weights[i]*w[j]/s[i]
            d[e] = weights[n+j]*w[i]/s[j]
        H, G = quote(c, d, R)
        low += sum(c[e]*root_bound(H[e], False)+d[e]*root_bound(G[e], False)
                   for e in range(m))
    if radius:
        # An outer edge is paired by its complementary step. The
        # total demand per edge uses the mass-one inner weighting.
        a = sum(weights[i]/s[i] for i in range(n))
        b = sum(weights[n+i]/s[i] for i in range(n))
        low += 2*radius*root_bound(a*b, False)
        rate = Q(max(1, round(float(outer.value[0])*scale)), scale)
        for i in range(n):
            high[i] += radius*rate/s[i]
            high[n+i] += radius/(rate*s[i])
    low /= sum(weights)
    upper = max(high)
    assert 1 < low <= upper
    unit = 10**9
    # Round outwards before displaying the two bounds.
    lo = low.numerator*unit//low.denominator
    hi = -((-upper.numerator*unit)//upper.denominator)
    print(f'q={q} n={(3*radius+1)*n}: [{lo//unit}.{lo%unit:09d}, {hi//unit}.{hi%unit:09d}]')
    return low, upper


def base():
    from math import isqrt, lcm
    A = graph(CASES[3][0])
    w, _, s = data(A, 3)
    # Both endpoints have mass one. Left tail 5, right head 9.
    n = lcm(*(int(z.q) for z in w))
    N = [int(z*n) for z in w]
    assert A[9, 5]
    gain = 0
    for j, k in [(2, 3), (7, 1)]:
        assert A[5, j] and A[j, k] and A[k, 9]
        gain += 2*isqrt(N[j]*N[k])
    goal = int((s[5]+s[9])*n)
    assert (n, gain, goal) == (2952242, 1465518, 1402722)
    assert (s[5]+s[9])*n == goal < gain
    print('Block certificate', n, N, gain, goal, gain-goal)


def main():
    base()
    for rows in [*NO_MOVE, *(c[0] for c in CASES)]:
        bracket(graph(rows), 3)
    F = graph(CASES[3][0])
    direct = bracket(sp.kronecker_product(sp.eye(4), F)+sp.kronecker_product(interval(1), sp.ones(11)), 3)
    for r in (1, 2, 4, 8, 16, 128):
        a, b = bracket(F, 3, r)
        assert b >= 1+Q(62796, 1402722+2*2952242*r)
        if r == 1:
            assert max(a, direct[0]) <= min(b, direct[1])
    for q in (4, 5, 6):
        n = 3*q-1
        F = sp.Matrix(n, n, lambda i, j: int((int(j)-int(i)) % n in (1, 3)))
        C = sp.Matrix(q+1, q+1, lambda i, j: int((int(j)-int(i)) % (q+1) == 1))
        bracket(subst(C, 0, F), q)


if __name__ == "__main__":
    main()
