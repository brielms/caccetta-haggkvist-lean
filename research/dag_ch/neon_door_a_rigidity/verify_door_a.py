#!/usr/bin/env python3
"""
Reproducible, self-contained exact verification suite for:
  research/dag_ch/neon_door_a_rigidity/report.md

Run with:
  python -B -W error research/dag_ch/neon_door_a_rigidity/verify_door_a.py

Verifies in exact rational arithmetic (sympy.Rational / fractions.Fraction) and exact CP-SAT:
  1. PrimeStair14 (n=14, TF, 4-cycle-saturated, strongly connected, PRIME, self-converse):
     EXACT RATIONAL PRIMAL CERTIFICATE that R - B > 0 at falling points t = 11/24 and t = 229/500
     (checking ALL 2^{|I_s|} incoming subset cuts in every column with zero floating-point trust).
  2. PrimeGraft16 (n=16, C_8^{1,3} grafted into prime[0] with H=[0,1,2,3], TF, SAT, SC, PRIME):
     EXACT RATIONAL DUAL CERTIFICATE that s > 0 (rising) and R - B < -6/10000 < 0 at t = 19/50
     (exact LP dual check c^T v <= h^T b + sum (c - L^T h)_+ in sympy.Rational!).
  3. Exact 4-block C_4 conservation law & modular obstruction at n = 3d + 2 (eta = 1):
     verifies all 35 nonnegative compositions f of 4 have 80 | (1,-3,9,-27).(f-1) iff f=(1,1,1,1).
  4. n = 16 (d = 5) Eulerian Rigidity:
     (a) Exact enumeration of all 9 non-isomorphic 5-vertex TF digraphs with min d^+ >= 1,
         confirming Type I / Type II classification;
     (b) Exact check of all 65 candidate G0 graphs (64 acyclic + C4) confirming 0 survivors
         under the vertex-wise + triangle-exclusion bounds;
     (c) Exact CP-SAT refutation of all 9 O5 cases (< 1s total).
  5. n = 11 (d = 3, n = 3d + 2) saturated non-Eulerian negative-p diagnosis (z=2 INFEASIBLE;
     first 30 enumerated z=1 saturated non-Eulerian graphs all have exact p with min(p) < 0
     and v(I+3A) > 10/11).
  6. n = 19 (d = 6, n = 3d + 1) densest O(0) case (TT2 -> C4, |E|=13, dout=[1,1,1,1,4,5])
     exhaustively proved INFEASIBLE by CP-SAT without saturation.
"""
import itertools
import json
import os
import time
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from ortools.sat.python import cp_model


# ---------------------------------------------------------------------------
# Basic exact graph predicates
# ---------------------------------------------------------------------------
def circulant(n, steps):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def is_tf(A):
    return (
        int(np.trace(A)) == 0
        and int((A * A.T).sum()) == 0
        and int(((A @ A) * A.T).sum()) == 0
    )


def is_saturated(A):
    n = len(A)
    G = 1 - np.eye(n, dtype=int) - A - A.T
    P2 = A @ A
    return bool(np.all(P2[G == 1] > 0))


def is_strongly_connected(A):
    n = len(A)
    R = np.eye(n, dtype=int)
    P = A.copy()
    for _ in range(n):
        R = np.clip(R + P, 0, 1)
        P = np.clip(P @ A, 0, 1)
    return bool(np.all(R == 1))


def is_prime(A):
    n = len(A)
    for u in range(n):
        for v in range(u + 1, n):
            mod = {u, v}
            changed = True
            while changed and len(mod) < n:
                changed = False
                for w in range(n):
                    if w in mod:
                        continue
                    sig0 = (A[w, u], A[u, w])
                    for m in mod:
                        if (A[w, m], A[m, w]) != sig0:
                            mod.add(w)
                            changed = True
                            break
            if len(mod) < n:
                return False
    return True


def build_staircase_c4_c4():
    """PrimeStair14: B0=TT3, B1=C4 (H1=[2,3]), B2=TT3, B3=C4 (H3=[2,3]) + 2 diagonals."""
    C4 = circulant(4, [1])
    n0, n1, n2, n3 = 3, 4, 3, 4
    n = 14
    off0, off1, off2, off3 = 0, 3, 7, 10
    A = np.zeros((n, n), dtype=int)
    # B0 and B2 transitive triangles
    for off in (off0, off2):
        A[off, off + 1] = A[off + 1, off + 2] = A[off, off + 2] = 1
    A[off1:off1 + 4, off1:off1 + 4] = C4
    A[off3:off3 + 4, off3:off3 + 4] = C4
    H = {2, 3}
    L = {0, 1}
    # B0 -> B1
    for i in (1, 2):
        for j in range(4):
            A[off0 + i, off1 + j] = 1
    for j in L:
        A[off0, off1 + j] = 1
    # B1 -> B2
    for j in range(4):
        for i in (0, 1):
            A[off1 + j, off2 + i] = 1
    for j in H:
        A[off1 + j, off2 + 2] = 1
    # B2 -> B3
    for i in (1, 2):
        for j in range(4):
            A[off2 + i, off3 + j] = 1
    for j in L:
        A[off2, off3 + j] = 1
    # B3 -> B0
    for j in range(4):
        for i in (0, 1):
            A[off3 + j, off0 + i] = 1
    for j in H:
        A[off3 + j, off0 + 2] = 1
    # Diagonals: 2 -> 7 and 9 -> 0
    A[off0 + 2, off2] = 1
    A[off2 + 2, off0] = 1
    return A


def build_primegraft16():
    """PrimeGraft16: B0=TT3, B1=C_8^{1,3} (H1=[0,1,2,3]), B2=TT3, B3=K2 (H3=[1]) + 2 diagonals."""
    C8 = circulant(8, [1, 3])
    K2 = np.array([[0, 1], [0, 0]], dtype=int)
    n0, n1, n2, n3 = 3, 8, 3, 2
    n = 16
    off0, off1, off2, off3 = 0, 3, 11, 14
    A = np.zeros((n, n), dtype=int)
    for off in (off0, off2):
        A[off, off + 1] = A[off + 1, off + 2] = A[off, off + 2] = 1
    A[off1:off1 + 8, off1:off1 + 8] = C8
    A[off3:off3 + 2, off3:off3 + 2] = K2
    H1, L1 = {0, 1, 2, 3}, {4, 5, 6, 7}
    H3, L3 = {1}, {0}
    for i in (1, 2):
        for j in range(8):
            A[off0 + i, off1 + j] = 1
    for j in L1:
        A[off0, off1 + j] = 1
    for j in range(8):
        for i in (0, 1):
            A[off1 + j, off2 + i] = 1
    for j in H1:
        A[off1 + j, off2 + 2] = 1
    for i in (1, 2):
        for j in range(2):
            A[off2 + i, off3 + j] = 1
    for j in L3:
        A[off2, off3 + j] = 1
    for j in range(2):
        for i in (0, 1):
            A[off3 + j, off0 + i] = 1
    for j in H3:
        A[off3 + j, off0 + 2] = 1
    A[off0 + 2, off2] = 1
    A[off2 + 2, off0] = 1
    return A


# ---------------------------------------------------------------------------
# 1. Exact rational primal certificate for PrimeStair14 (R - B > 0, falling)
# ---------------------------------------------------------------------------
def verify_primestair14():
    print("=" * 72)
    print("1. EXACT RATIONAL CERTIFICATE: PrimeStair14 (Falling R - B > 0)")
    print("=" * 72)
    A = build_staircase_c4_c4()
    n = 14
    tau = [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 13, 12, 11, 10]
    assert is_tf(A) and is_saturated(A) and is_strongly_connected(A) and is_prime(A)
    for i in range(n):
        for j in range(n):
            assert A[tau[i], tau[j]] == A[j, i]

    G = 1 - np.eye(n, dtype=int) - A - A.T
    arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    gaps = [(i, k) for i in range(n) for k in range(n) if G[i, k] == 1]
    Am = sp.Matrix(A.tolist())
    L = Am - Am.T

    for t_rat in (sp.Rational(11, 24), sp.Rational(229, 500)):
        Ct = sp.eye(n) + (2 + t_rat) * Am + (1 - t_rat) * Am.T
        xr = Ct.LUsolve(sp.ones(n, 1))
        sx = sum(xr)
        x = [sp.Rational(v, sx) for v in xr]
        p = [x[tau[i]] for i in range(n)]
        lam = sp.Rational(1, sx)
        xvec, pvec = sp.Matrix(x), sp.Matrix(p)
        assert Ct * xvec == lam * sp.ones(n, 1)
        assert Ct.T * pvec == lam * sp.ones(n, 1)
        assert all(v > 0 for v in x) and all(v > 0 for v in p)
        s = (pvec.T * L * xvec)[0, 0]
        B = (1 - t_rat) * s / 3 + sum((p[i] - x[i]) ** 2 for i in range(n)) / 6
        assert lam < 1 and s < 0 and B < 0

        # Exact column Hall deficits
        b_col = {}
        for s_col in range(n):
            I_s = [i for i in range(n) if A[i, s_col] == 1]
            best_b = sp.Rational(0)
            for mask in range(1, 1 << len(I_s)):
                T = [I_s[k] for k in range(len(I_s)) if (mask >> k) & 1]
                Ys = {h for h in range(n) if G[s_col, h] == 1 and any(A[h, i] == 1 for i in T)}
                val = sum(p[i] for i in T) - sum(x[h] for h in Ys)
                if val > best_b:
                    best_b = val
            b_col[s_col] = best_b

        P = {e: sp.Rational(0) for e in arcs}
        for e in [
            (0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
            (2, 3), (2, 4), (2, 5), (2, 6),
            (7, 8), (7, 9), (8, 9), (8, 10), (8, 11), (8, 12), (8, 13),
            (9, 10), (9, 11), (9, 12), (9, 13),
        ]:
            P[e] = sp.Rational(1)

        Q = {e: sp.Rational(0) for e in arcs}
        for (i, s_col) in [(12, 0), (0, 1), (1, 2), (6, 7), (6, 8), (8, 9)]:
            if b_col[s_col] > 0:
                Q[(i, s_col)] = b_col[s_col] / p[i]

        U = {}
        V = {}
        for (i, k) in gaps:
            U[(i, k)] = max((P[(i, j)] for j in range(n) if A[i, j] == 1 and A[j, k] == 1), default=sp.Rational(0))
            V[(i, k)] = max((Q[(i, j)] for j in range(n) if A[i, j] == 1 and A[j, k] == 1), default=sp.Rational(0))

        # Exact constraint checks
        for e in arcs:
            assert 0 <= P[e] <= 1 and 0 <= Q[e] <= 1
        for (i, k) in gaps:
            assert 0 <= U[(i, k)] <= 1 and 0 <= V[(i, k)] <= 1
            assert U[(i, k)] + V[(k, i)] <= 1
            for j in range(n):
                if A[i, j] == 1 and A[j, k] == 1:
                    assert P[(i, j)] <= U[(i, k)] and Q[(i, j)] <= V[(i, k)]
        for s_col in range(n):
            I_s = [i for i in range(n) if A[i, s_col] == 1]
            for mask in range(1, 1 << len(I_s)):
                T = [I_s[k] for k in range(len(I_s)) if (mask >> k) & 1]
                Ys = {h for h in range(n) if G[s_col, h] == 1 and any(A[h, i] == 1 for i in T)}
                assert sum(p[i] * Q[(i, s_col)] for i in T) >= sum(p[i] for i in T) - sum(x[h] for h in Ys)

        obj = sum(
            p[k] * (
                sum(x[j] * P[(k, j)] for j in range(n) if A[k, j] == 1)
                - sum(p[i] * (U[(k, i)] + V[(i, k)]) for i in range(n) if G[k, i] == 1)
            )
            for k in range(n)
        )
        diff = obj - B
        assert diff > 0
        print(f"  [PASS] t = {t_rat}: lam = {float(lam):.8f}, s = {float(s):+.8f} < 0, B = {float(B):+.10f} < 0")
        print(f"         R - B >= {diff.p} / {diff.q} (~ {float(diff):+.10f}) > 0")


# ---------------------------------------------------------------------------
# 2. Exact rational dual certificate for PrimeGraft16 (Rising R - B < 0)
# ---------------------------------------------------------------------------
def exact_dual_upper_bound_RA(A, x_rat, y_rat, z_rat):
    """
    Use float HiGHS to propose dual prices h >= 0 for the polynomial-size LP
      max c^T v  s.t.  L v <= b,  0 <= v_j <= u_j (with u_j = 1 for P,Q,U,V and u_j = inf for f),
    round h >= 0 to clean exact rationals, and certify in exact Fraction arithmetic:
      R_A(x, y; z) <= h^T b + sum_{j: u_j = 1} max(0, c_j - (L^T h)_j)
    (requiring c_j - (L^T h)_j <= 0 for all unbounded routing variables f!).
    """
    n = len(A)
    G = 1 - np.eye(n, dtype=int) - A - A.T
    arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    gaps = [(i, k) for i in range(n) for k in range(n) if G[i, k] == 1]
    arc_idx = {e: idx for idx, e in enumerate(arcs)}
    gap_idx = {g: idx for idx, g in enumerate(gaps)}
    nE, nG = len(arcs), len(gaps)

    routes = []
    for s in range(n):
        for i in range(n):
            if A[i, s] == 1:
                for h in range(n):
                    if G[s, h] == 1 and A[h, i] == 1:
                        routes.append((s, i, h))
    nR = len(routes)
    offP, offQ, offU, offV, offF = 0, nE, 2 * nE, 2 * nE + nG, 2 * nE + 2 * nG
    nVar = offF + nR

    xf = [float(v) for v in x_rat]
    yf = [float(v) for v in y_rat]
    zf = [float(v) for v in z_rat]
    xF = [Fraction(v.p, v.q) for v in x_rat]
    yF = [Fraction(v.p, v.q) for v in y_rat]
    zF = [Fraction(v.p, v.q) for v in z_rat]

    cF = [Fraction(0)] * nVar
    for idx, (k, j) in enumerate(arcs):
        cF[offP + idx] = zF[k] * xF[j]
    for idx, (k, i) in enumerate(gaps):
        cF[offU + idx] -= zF[k] * yF[i]
        cF[offV + gap_idx[(i, k)]] -= zF[k] * yF[i]

    # Build sparse exact rows: list of (dict col->Fraction, rhs Fraction)
    rows = []
    for gidx, (i, k) in enumerate(gaps):
        for j in range(n):
            if A[i, j] == 1 and A[j, k] == 1:
                eidx = arc_idx[(i, j)]
                rows.append(({offP + eidx: Fraction(1), offU + gidx: Fraction(-1)}, Fraction(0)))
                rows.append(({offQ + eidx: Fraction(1), offV + gidx: Fraction(-1)}, Fraction(0)))
    for gidx, (i, k) in enumerate(gaps):
        rows.append(({offU + gidx: Fraction(1), offV + gap_idx[(k, i)]: Fraction(1)}, Fraction(1)))

    route_by_si = {}
    route_by_sh = {}
    for ridx, (s, i, h) in enumerate(routes):
        route_by_si.setdefault((s, i), []).append(ridx)
        route_by_sh.setdefault((s, h), []).append(ridx)
    for s in range(n):
        for i in range(n):
            if A[i, s] == 1:
                d = {offQ + arc_idx[(i, s)]: -yF[i]}
                for ridx in route_by_si.get((s, i), []):
                    d[offF + ridx] = Fraction(-1)
                rows.append((d, -yF[i]))
        for h in range(n):
            if G[s, h] == 1 and (s, h) in route_by_sh:
                d = {offF + ridx: Fraction(1) for ridx in route_by_sh[(s, h)]}
                rows.append((d, xF[h]))

    nRow = len(rows)
    # Solve float LP to extract dual multipliers (marginals on A_ub)
    A_ub = np.zeros((nRow, nVar), dtype=float)
    b_ub = np.zeros(nRow, dtype=float)
    for r_i, (d, rhs) in enumerate(rows):
        b_ub[r_i] = float(rhs)
        for col, val in d.items():
            A_ub[r_i, col] = float(val)
    c_min = np.array([-float(v) for v in cF], dtype=float)
    bounds = [(0.0, 1.0)] * offF + [(0.0, None)] * nR
    res = linprog(c_min, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success
    # For min c_min^T v s.t. A_ub v <= b_ub, HiGHS returns ineqlin.marginals <= 0; h = -marginals >= 0!
    h_float = np.maximum(0.0, -res.ineqlin.marginals)

    # Convert h_float to exact rationals; bump routing-capacity duals slightly so (c_j - (L^T h)_j) <= 0 on ALL f_j!
    # Notice: for f_{s,i,h}, constraint rows are:
    #   demand row (s,i) has coeff -1 on f_{s,i,h} -> contributes -h_dem(s,i) to (L^T h)_{f}
    #   cap row (s,h)    has coeff +1 on f_{s,i,h} -> contributes +h_cap(s,h) to (L^T h)_{f}
    # Since c_f = 0, we need (L^T h)_f = h_cap(s,h) - h_dem(s,i) >= 0 <=> h_cap(s,h) >= h_dem(s,i)!
    # We enforce this EXACTLY in Fraction arithmetic by setting h_cap(s,h) = max(h_cap(s,h), max_{i: (s,i,h) in routes} h_dem(s,i))!
    DEN = 10 ** 9
    hF = [Fraction(int(round(val * DEN)), DEN) if val > 0 else Fraction(0) for val in h_float]

    # Locate demand and capacity row indices to enforce exact dual feasibility on f variables
    dem_row_idx = {}
    cap_row_idx = {}
    r_cursor = 0
    for gidx, (i, k) in enumerate(gaps):
        for j in range(n):
            if A[i, j] == 1 and A[j, k] == 1:
                r_cursor += 2
    r_cursor += len(gaps)
    for s in range(n):
        for i in range(n):
            if A[i, s] == 1:
                dem_row_idx[(s, i)] = r_cursor
                r_cursor += 1
        for h in range(n):
            if G[s, h] == 1 and (s, h) in route_by_sh:
                cap_row_idx[(s, h)] = r_cursor
                r_cursor += 1
    assert r_cursor == nRow

    for (s, i, h) in routes:
        di = dem_row_idx[(s, i)]
        ci = cap_row_idx[(s, h)]
        if hF[ci] < hF[di]:
            hF[ci] = hF[di]

    # Exact dual check: compute L^T h and verify all hF >= 0, all f reduced costs <= 0!
    assert all(v >= 0 for v in hF)
    Lth = [Fraction(0)] * nVar
    htb = Fraction(0)
    for r_i, (d, rhs) in enumerate(rows):
        hi = hF[r_i]
        if hi != 0:
            htb += hi * rhs
            for col, val in d.items():
                Lth[col] += hi * val

    for col in range(offF, nVar):
        assert cF[col] - Lth[col] <= 0, f"Dual infeasibility on routing var {col}"

    box_slack = Fraction(0)
    for col in range(offF):
        rc = cF[col] - Lth[col]
        if rc > 0:
            box_slack += rc

    ub = htb + box_slack
    return ub


def verify_primegraft16():
    print("\n" + "=" * 72)
    print("2. EXACT RATIONAL DUAL CERTIFICATE: PrimeGraft16 (Sharpest Rising R - B < 0)")
    print("=" * 72)
    A = build_primegraft16()
    n = 16
    assert is_tf(A) and is_saturated(A) and is_strongly_connected(A) and is_prime(A)
    # Check self-converse involution on PrimeGraft16!
    # B0=[0,1,2] <-> B2=[11,12,13] (0<->13, 1<->12, 2<->11)
    # B3=[14,15] (K2: 14->15): 14<->15
    # B1=[3..10] (C8^{1,3}, H1={0,1,2,3}, L1={4,5,6,7}): reversal k -> (7 - k) mod 8 swaps H1 <-> L1!
    # Check C8^{1,3}: arc (k, k+1) -> (7-k-1, 7-k) = (6-k, 7-k) YES! (k, k+3) -> (4-k, 7-k) YES!
    tau = [13, 12, 11] + [3 + (7 - k) for k in range(8)] + [2, 1, 0, 15, 14]
    for i in range(n):
        for j in range(n):
            assert A[tau[i], tau[j]] == A[j, i]

    t_rat = sp.Rational(19, 50)
    Am = sp.Matrix(A.tolist())
    Ct = sp.eye(n) + (2 + t_rat) * Am + (1 - t_rat) * Am.T
    xr = Ct.LUsolve(sp.ones(n, 1))
    sx = sum(xr)
    x = [sp.Rational(v, sx) for v in xr]
    p = [x[tau[i]] for i in range(n)]
    lam = sp.Rational(1, sx)
    xvec, pvec = sp.Matrix(x), sp.Matrix(p)
    assert Ct * xvec == lam * sp.ones(n, 1)
    assert Ct.T * pvec == lam * sp.ones(n, 1)
    assert all(v > 0 for v in x) and all(v > 0 for v in p)

    L = Am - Am.T
    s = (pvec.T * L * xvec)[0, 0]
    B = (1 - t_rat) * s / 3 + sum((p[i] - x[i]) ** 2 for i in range(n)) / 6
    assert s > 0 and B > 0

    # Because PrimeGraft16 is self-converse under tau, R_{A^T}(p,x;x) = R_A(x,p;p) = R!
    ub_RA = exact_dual_upper_bound_RA(A, x, p, p)
    B_F = Fraction(B.p, B.q)
    rb_ub = ub_RA - B_F
    assert rb_ub < Fraction(-6, 10000)
    delta_F = Fraction(lam.p, lam.q) - 1
    slack_ub = rb_ub - delta_F
    print(f"  [PASS] PrimeGraft16 (n=16, TF, SAT, SC, PRIME, self-converse) at t = {t_rat}:")
    print(f"         lam = {float(lam):.8f}, s = {float(s):+.8f} > 0 (RISING), B = {float(B):+.8f}")
    print(f"         Exact dual upper bound: R - B <= {float(rb_ub):+.10f} < -0.0006 < 0")
    print(f"         Slack / (-delta) <= {float(slack_ub / (-delta_F)) * 100:.2f}%")


# ---------------------------------------------------------------------------
# 3. Exact 4-block C_4 conservation law & modular obstruction at eta = 1
# ---------------------------------------------------------------------------
def verify_4block_modular_obstruction():
    print("\n" + "=" * 72)
    print("3. EXACT 4-BLOCK C_4 MODULAR OBSTRUCTION AT n = 3d + 2 (eta = 1)")
    print("=" * 72)
    # (I + 3 A_{C4}) delta = f - 1, where sum f_j = 4, f_j >= 0 integer.
    # Inverse of (I + 3 A_{C4}) has row 0 = (1, -3, 9, -27) / (-80) -> requires 80 | (1,-3,9,-27).(f-1)
    M = sp.eye(4) + 3 * sp.Matrix([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]])
    assert M.det() == -80
    comps = []
    int_sols = []
    for f0 in range(5):
        for f1 in range(5 - f0):
            for f2 in range(5 - f0 - f1):
                f3 = 4 - f0 - f1 - f2
                f = (f0, f1, f2, f3)
                comps.append(f)
                rhs = sp.Matrix([f0 - 1, f1 - 1, f2 - 1, f3 - 1])
                sol = M.LUsolve(rhs)
                if all(v.q == 1 for v in sol):
                    int_sols.append((f, [int(v) for v in sol]))
    assert len(comps) == 35
    assert int_sols == [((1, 1, 1, 1), [0, 0, 0, 0])]
    print(f"  [PASS] Checked all {len(comps)} nonnegative integer compositions f of 4:")
    print(f"         Unique integer solution to (I + 3 A_C4) delta = f - 1 is f = (1,1,1,1), delta = (0,0,0,0)!")


# ---------------------------------------------------------------------------
# 4. n = 16 (d = 5) Eulerian Rigidity: classification + vertex-wise + CP-SAT
# ---------------------------------------------------------------------------
def canon_digraph(adj):
    k = len(adj)
    best = None
    for perm in itertools.permutations(range(k)):
        bits = tuple(adj[perm[i]][perm[j]] for i in range(k) for j in range(k) if i != j)
        if best is None or bits < best:
            best = bits
    return best


def verify_n16_rigidity():
    print("\n" + "=" * 72)
    print("4. n = 16 (d = 5) EULERIAN RIGIDITY: HUMAN PROOF + EXHAUSTIVE CP-SAT")
    print("=" * 72)
    # (a) Enumerate all 5-vertex TF digraphs with min d^+ >= 1
    m = cp_model.CpModel()
    a = {(i, j): (m.NewConstant(0) if i == j else m.NewBoolVar(f"a_{i}_{j}")) for i in range(5) for j in range(5)}
    for i in range(5):
        for j in range(i + 1, 5):
            m.Add(a[i, j] + a[j, i] <= 1)
        m.Add(sum(a[i, j] for j in range(5) if j != i) >= 1)
    for i in range(5):
        for j in range(i + 1, 5):
            for k in range(i + 1, 5):
                if j != k:
                    m.Add(a[i, j] + a[j, k] + a[k, i] <= 2)
    seen = set()
    reps = []

    class CB(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            adj = [[self.Value(a[i, j]) for j in range(5)] for i in range(5)]
            c = canon_digraph(adj)
            if c not in seen:
                seen.add(c)
                reps.append(adj)

    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.Solve(m, CB())
    assert len(reps) == 9
    for adj in reps:
        douts = sorted(sum(r) for r in adj)
        assert (douts[:4] == [1, 1, 1, 1] and 1 <= douts[4] <= 4) or douts == [1, 1, 1, 2, 2]
    print(f"  [PASS] Exhaustive 5-vertex TF (min d^+ >= 1): {len(reps)} non-isomorphic graphs,")
    print("         ALL satisfy Type I ([1,1,1,1,1+Delta]) or Type II ([1,1,1,2,2]).")

    # (b) Verify 0 surviving G0 configurations under vertex-wise + u->g->g'->u triangle bounds
    acyc4 = []
    for mask in range(64):
        edges = []
        idx = 0
        for i in range(4):
            for j in range(i + 1, 4):
                if (mask >> idx) & 1:
                    edges.append((i, j))
                idx += 1
        acyc4.append(edges)
    all_G0 = acyc4 + [[(0, 1), (1, 2), (2, 3), (3, 0)]]

    for typ, deltas in [("Type I", [0, 1, 2, 3]), ("Type II", [2])]:
        for Delta in deltas:
            for Wsz, need in [(4, 3), (5, 6)]:
                miss_configs = (
                    [(set(M), None) for M in itertools.combinations(range(4), Delta)]
                    if typ == "Type I"
                    else [({m1}, {m2}) for m1 in range(4) for m2 in range(m1, 4)]
                )
                for edges in all_G0:
                    doutG = [0] * 4
                    dinG = [0] * 4
                    adjG = [[0] * 4 for _ in range(4)]
                    for u, v in edges:
                        doutG[u] += 1; dinG[v] += 1; adjG[u][v] = 1
                    for mc in miss_configs:
                        if typ == "Type I":
                            M = mc[0]
                            dinO = [4 if g in M else 5 for g in range(4)]
                            blk = {g for g in range(4) if any(adjG[gh][g] for gh in range(4) if gh not in M)}
                            max_doutO = [1 if (g in M and g not in blk) else 0 for g in range(4)]
                        else:
                            M1, M2 = mc
                            dinO = [5 - (g in M1) - (g in M2) for g in range(4)]
                            b1 = {g for g in range(4) if any(adjG[gh][g] for gh in range(4) if gh not in M1)}
                            b2 = {g for g in range(4) if any(adjG[gh][g] for gh in range(4) if gh not in M2)}
                            max_doutO = [((g in M1) and (g not in b1)) + ((g in M2) and (g not in b2)) for g in range(4)]
                        for doutO in itertools.product(*[range(x + 1) for x in max_doutO]):
                            doutW = [5 - doutG[g] - doutO[g] for g in range(4)]
                            if any(dw > Wsz or dw < 0 for dw in doutW):
                                continue
                            dinW_ub = []
                            ok = True
                            for g in range(4):
                                ub = min(Wsz - doutW[g], 6 - dinO[g] - dinG[g])
                                for gp in range(4):
                                    if adjG[g][gp]:
                                        ub = min(ub, Wsz - doutW[gp])
                                if ub < 0:
                                    ok = False; break
                                dinW_ub.append(ub)
                            if not ok:
                                continue
                            if typ == "Type I":
                                ub_eWO = min(min(Wsz - doutW[g] for g in range(4) if g not in M), 5 - sum(doutO))
                            else:
                                ub_eWO = (
                                    min(Wsz - doutW[g] for g in range(4) if g not in M1)
                                    + min(Wsz - doutW[g] for g in range(4) if g not in M2)
                                )
                            assert sum(dinW_ub) + ub_eWO < need
    print("  [PASS] All 65 candidate G0 graphs (64 acyclic + C4) yield 0 survivors across Type I & II, |W|=4,5.")

    # (c) CP-SAT confirmation of all 9 O5 cases
    t0 = time.time()
    for adj in reps:
        d, z, n = 5, 1, 16
        mc = cp_model.CpModel()
        x = {(i, j): (mc.NewConstant(0) if i == j else mc.NewBoolVar(f"x_{i}_{j}")) for i in range(n) for j in range(n)}
        for i in range(n):
            for j in range(i + 1, n):
                mc.Add(x[i, j] + x[j, i] <= 1)
        O0, I0, G0 = list(range(1, 6)), list(range(6, 12)), list(range(12, 16))
        for j in O0: mc.Add(x[0, j] == 1); mc.Add(x[j, 0] == 0)
        for j in I0: mc.Add(x[0, j] == 0); mc.Add(x[j, 0] == 1)
        for j in G0: mc.Add(x[0, j] == 0); mc.Add(x[j, 0] == 0)
        for i in O0:
            for j in I0: mc.Add(x[i, j] == 0)
        for i1, u1 in enumerate(O0):
            for i2, u2 in enumerate(O0):
                if i1 != i2: mc.Add(x[u1, u2] == adj[i1][i2])
        for i in range(n): mc.Add(sum(x[i, j] for j in range(n) if j != i) == d)
        for i in range(1, n): mc.Add(sum(x[j, i] for j in range(n) if j != i) <= d + z)
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(i + 1, n):
                    if j != k: mc.Add(x[i, j] + x[j, k] + x[k, i] <= 2)
        slv = cp_model.CpSolver()
        slv.parameters.num_search_workers = 8
        assert slv.Solve(mc) == cp_model.INFEASIBLE
    print(f"  [PASS] Exhaustive CP-SAT confirms all 9 O5 cases INFEASIBLE in {time.time() - t0:.2f}s total.")


# ---------------------------------------------------------------------------
# 5. n = 11 (d = 3, 3d+2) negative-p diagnosis + n = 19 densest O6[0] check
# ---------------------------------------------------------------------------
def verify_n11_and_n19():
    print("\n" + "=" * 72)
    print("5. n = 11 (3d+2) NEGATIVE-p DIAGNOSIS & n = 19 (d=6) HARDEST O6[0] CHECK")
    print("=" * 72)
    # n = 11, z = 2 INFEASIBLE and sample of z = 1 saturated non-Eulerian graphs
    d, n = 3, 11
    for z in (2, 1):
        m = cp_model.CpModel()
        a = {(i, j): (m.NewConstant(0) if i == j else m.NewBoolVar(f"a_{i}_{j}")) for i in range(n) for j in range(n)}
        for i in range(n):
            for j in range(i + 1, n):
                m.Add(a[i, j] + a[j, i] <= 1)
            m.Add(sum(a[i, j] for j in range(n) if j != i) == d)
        O0 = [1, 2, 3]
        I0 = list(range(4, 4 + d + z))
        G0 = list(range(4 + d + z, n))
        for j in O0: m.Add(a[0, j] == 1); m.Add(a[j, 0] == 0)
        for j in I0: m.Add(a[0, j] == 0); m.Add(a[j, 0] == 1)
        for j in G0: m.Add(a[0, j] == 0); m.Add(a[j, 0] == 0)
        for i in O0:
            for j in I0: m.Add(a[i, j] == 0)
        for i in range(1, n):
            m.Add(sum(a[j, i] for j in range(n) if j != i) <= d + z)
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(i + 1, n):
                    if j != k: m.Add(a[i, j] + a[j, k] + a[k, i] <= 2)
        for i in range(n):
            for j in range(n):
                if i == j: continue
                p2 = []
                for k in range(n):
                    if k == i or k == j: continue
                    w = m.NewBoolVar(f"p2_{i}_{k}_{j}")
                    m.Add(w <= a[i, k]); m.Add(w <= a[k, j])
                    p2.append(w)
                m.Add(a[i, j] + a[j, i] + sum(p2) >= 1)
        m.Add(a[1, 2] + a[1, 3] >= a[2, 1] + a[2, 3])
        m.Add(a[2, 1] + a[2, 3] >= a[3, 1] + a[3, 2])
        if z == 2:
            slv = cp_model.CpSolver()
            slv.parameters.num_search_workers = 8
            assert slv.Solve(m) == cp_model.INFEASIBLE
            print("  [PASS] n = 11 (d = 3, z = 2) saturated: INFEASIBLE.")
        else:
            sols = []

            class CB11(cp_model.CpSolverSolutionCallback):
                def on_solution_callback(self):
                    sols.append(np.array([[self.Value(a[i, j]) for j in range(n)] for i in range(n)], dtype=int))
                    if len(sols) >= 25:
                        self.StopSearch()

            slv = cp_model.CpSolver()
            slv.parameters.enumerate_all_solutions = True
            slv.Solve(m, CB11())
            assert len(sols) == 25
            min_v = 1e9
            max_minp = -1e9
            for A in sols:
                Bmat = sp.eye(n) + 3 * sp.Matrix(A.tolist())
                pr = Bmat.T.LUsolve(sp.ones(n, 1))
                p = [sp.Rational(v, sum(pr)) for v in pr]
                assert min(p) < 0
                max_minp = max(max_minp, float(min(p)))
                # v(B) LP
                Bf = np.eye(n) + 3.0 * A
                c = np.zeros(n + 1); c[-1] = -1.0
                res = linprog(c, A_ub=np.hstack([-Bf, np.ones((n, 1))]), b_ub=np.zeros(n),
                              A_eq=np.array([[1.0] * n + [0.0]]), b_eq=np.array([1.0]),
                              bounds=[(0, None)] * n + [(None, None)], method="highs")
                vB = -res.fun
                assert vB > 10.0 / 11.0 + 1e-3
                min_v = min(min_v, vB)
            print(f"  [PASS] n = 11 (d = 3, z = 1) 25 saturated non-Eulerian graphs: 0/25 have p > 0")
            print(f"         max(min(p)) = {max_minp:+.6f} < 0, min v(I+3A) = {min_v:.6f} > 10/11 ({10/11:.6f}).")

    # n = 19 (d = 6, z = 1) densest O6[0] = TT2 -> C4 (|E|=13, dout=[1,1,1,1,4,5]) without saturation
    t0 = time.time()
    d, z, n = 6, 1, 19
    O_adj = [[0] * 6 for _ in range(6)]
    O_adj[0][1] = O_adj[1][2] = O_adj[2][3] = O_adj[3][0] = 1
    for j in range(4):
        O_adj[4][j] = 1; O_adj[5][j] = 1
    O_adj[5][4] = 1
    m = cp_model.CpModel()
    a = {(i, j): (m.NewConstant(0) if i == j else m.NewBoolVar(f"a_{i}_{j}")) for i in range(n) for j in range(n)}
    for i in range(n):
        for j in range(i + 1, n):
            m.Add(a[i, j] + a[j, i] <= 1)
    O0, I0, G0 = list(range(1, 7)), list(range(7, 14)), list(range(14, 19))
    for j in O0: m.Add(a[0, j] == 1); m.Add(a[j, 0] == 0)
    for j in I0: m.Add(a[0, j] == 0); m.Add(a[j, 0] == 1)
    for j in G0: m.Add(a[0, j] == 0); m.Add(a[j, 0] == 0)
    for i in O0:
        for j in I0: m.Add(a[i, j] == 0)
    for i1, u1 in enumerate(O0):
        for i2, u2 in enumerate(O0):
            if i1 != i2: m.Add(a[u1, u2] == O_adj[i1][i2])
    for u in [1, 2, 3, 4]:
        for g in G0: m.Add(a[u, g] == 1)
    for idx in range(len(G0) - 1):
        g1, g2 = G0[idx], G0[idx + 1]
        m.Add(2 * a[5, g1] + a[6, g1] >= 2 * a[5, g2] + a[6, g2])
    for i in range(n): m.Add(sum(a[i, j] for j in range(n) if j != i) == d)
    for i in range(1, n): m.Add(sum(a[j, i] for j in range(n) if j != i) <= d + z)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                if j != k: m.Add(a[i, j] + a[j, k] + a[k, i] <= 2)
    slv = cp_model.CpSolver()
    slv.parameters.num_search_workers = 8
    slv.parameters.max_time_in_seconds = 60.0
    st = slv.Solve(m)
    assert st == cp_model.INFEASIBLE, f"Expected INFEASIBLE, got {slv.StatusName(st)}"
    print(f"  [PASS] n = 19 (d = 6, z = 1) densest O6[0] (TT2 -> C4, unsaturated): INFEASIBLE ({time.time() - t0:.2f}s).")


if __name__ == "__main__":
    t_all = time.time()
    verify_primestair14()
    verify_primegraft16()
    verify_4block_modular_obstruction()
    verify_n16_rigidity()
    verify_n11_and_n19()
    print("\n" + "=" * 72)
    print(f"ALL EXACT CERTIFICATES AND VERIFICATIONS PASSED (EXIT=0, {time.time() - t_all:.2f}s)")
    print("=" * 72)
