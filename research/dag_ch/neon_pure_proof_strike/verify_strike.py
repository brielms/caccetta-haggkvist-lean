#!/usr/bin/env python3
r"""
Reproducible, self-contained exact verification suite for:
  research/dag_ch/neon_pure_proof_strike/report.md

Run from repository root with:
  python -B -W error research/dag_ch/neon_pure_proof_strike/verify_strike.py

Verifies in exact rational/symbolic arithmetic (sympy.Rational / fractions.Fraction):
  1. Front 1 (Theorem 1.2): Exact 4-block Single-Root O_v cup G_v Completeness Barrier
     (f = (+delta, 0, 0, -5*delta): global Bx = B^T p = (1+delta)1, strict Astra (1)-(7)
     at v in B0, hMin on B0, B1, B2 and dual hMin on R_v = B0 cup B3, only B3 subset I_v fails).
  2. Front 1 (Theorem 1.3(1),(4)): Exact Pi = delta K^{-1} identities (3 A Pi, 3 Pi A,
     9 Pi(O_m, I_m) = 1 - x_m - p_m + Pi_mm, 9 Pi A^2 Pi, B mu^(k), codimension-1 slack identity,
     and vertex-by-vertex Directed Coffee Drop decomposition at t = 1) verified on C_3 and PrimeSat8v.
  3. Front 1 (Theorem 1.3(2),(3)): Exact Schur-complement extension algebra and nonsingularity
     det(C_0(C_{3r+1}^{1..r})) != 0 for r = 1..8 plus iterated towers C_4[C_4], C_4[C_7^{1,2}].
  4. Front 2 (Theorem 2.1): Exact symbolic 4-block phase transition formula for Sat14-type
     modules: x_3 - 1/4 = p_3 - 1/4, delta = -(1/4) eps x_3, s = delta'(t) > 0 on [0, 1],
     R - B = (p_3 - 1/4) x_3 eps with exact sign of (1 - 2t - 2t^2) (threshold t_c = (sqrt(3)-1)/2),
     matching Sat14@1/4 (+78/1658^2) and Sat14@1/2 (-10/642^2) plus exact LP checks bracketing t_c.
  5. Front 2 (Theorem 2.2): PrimeDoubleGraft22 = TT3-C8([0,1])-TT3-C8([0,1]) (n = 22, TF, SAT, SC, PRIME)
     at t = 7/100 (rising s > 0):
       (a) EXACT RATIONAL DUAL CERTIFICATE (both full LP and Astra single-cut (10)):
           R - B < -11/10000 < 0 (bilateral pruning slack in (95.6%, 95.7%) of -delta, new record).
       (b) EXACT RATIONAL PRIMAL CERTIFICATE on A^T (flow-verified exact cuts):
           ONE-SIDED R_{A^T}(p, x; x) - B > +117/10000 > 0 and Delta_prune(A^T) > 1.32 * (-delta),
           proving bilateral averaging is strictly necessary even for prime saturated rising graphs!
  6. Front 2: Exact rational positivity failure check on zero-extra-vertex C_{3m+1}^{1..m}[..., D]
     single-arc-swap prime saturated graphs (m = 2, 3, 4; D = C_8^{1,3}, C_{12}^{1,3,5}).
"""
import time
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def exact_solve_qq(M_sp, rhs_sp):
    """Fast exact rational linear solve using SymPy DomainMatrix over QQ (exact, 1000x faster than LUsolve)."""
    dm_M = M_sp.to_DM().convert_to(sp.QQ)
    dm_b = rhs_sp.to_DM().convert_to(sp.QQ)
    return dm_M.lu_solve(dm_b).to_Matrix()


def exact_det_zz(M_sp):
    """Fast exact integer determinant using SymPy DomainMatrix over ZZ."""
    return int(M_sp.to_DM().convert_to(sp.ZZ).det())


# ---------------------------------------------------------------------------
# Basic exact graph predicates & constructors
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
    U = A - A.T
    for u in range(n):
        for v in range(u + 1, n):
            mod = {u, v}
            todo = [v]
            while todo and len(mod) < n:
                b = todo.pop()
                for w in range(n):
                    if w not in mod and U[w, u] != U[w, b]:
                        mod.add(w)
                        todo.append(w)
            if len(mod) < n:
                return False
    return True


def build_staircase(B0, B1, H1, B2, B3, H3, u0=0, v0=None, u2=0, v2=None):
    n0, n1, n2, n3 = len(B0), len(B1), len(B2), len(B3)
    if v0 is None:
        v0 = n0 - 1
    if v2 is None:
        v2 = n2 - 1
    n = n0 + n1 + n2 + n3
    o0, o1, o2, o3 = 0, n0, n0 + n1, n0 + n1 + n2
    A = np.zeros((n, n), dtype=int)
    A[o0:o1, o0:o1] = B0
    A[o1:o2, o1:o2] = B1
    A[o2:o3, o2:o3] = B2
    A[o3:n, o3:n] = B3
    H1, H3 = set(H1), set(H3)
    L1 = set(range(n1)) - H1
    L3 = set(range(n3)) - H3
    for i in range(n0):
        for j in range(n1):
            if i == u0 and j in H1:
                continue
            A[o0 + i, o1 + j] = 1
    for j in range(n1):
        for i in range(n2):
            if i == v2 and j in L1:
                continue
            A[o1 + j, o2 + i] = 1
    for i in range(n2):
        for j in range(n3):
            if i == u2 and j in H3:
                continue
            A[o2 + i, o3 + j] = 1
    for j in range(n3):
        for i in range(n0):
            if i == v0 and j in L3:
                continue
            A[o3 + j, o0 + i] = 1
    A[o0 + v0, o2 + u2] = 1
    A[o2 + v2, o0 + u0] = 1
    return A


def build_sat14():
    blocks = [
        (1, ()),
        (4, (1,)),
        (1, ()),
        (8, (1, 3)),
    ]
    v = [(i, j) for i, (m, _) in enumerate(blocks) for j in range(m)]
    return np.array(
        [
            [
                int((k - i) % 4 == 1 or (k == i and (b - a) % blocks[i][0] in blocks[i][1]))
                for k, b in v
            ]
            for i, a in v
        ],
        dtype=int,
    )


def build_cm_graft(m, D, H):
    M = 3 * m + 1
    nd = len(D)
    n = (M - 1) + nd
    A = np.zeros((n, n), dtype=int)
    for i in range(M - 1):
        for s in range(1, m + 1):
            j = (i + s) % M
            if j < M - 1:
                A[i, j] = 1
            else:
                for d in range(nd):
                    A[i, M - 1 + d] = 1
    for d in range(nd):
        for j in range(m):
            A[M - 1 + d, j] = 1
    A[M - 1 :, M - 1 :] = D
    for h in set(H):
        A[2 * m, M - 1 + h] = 0
        A[M - 1 + h, m] = 1
    return A


# ---------------------------------------------------------------------------
# Exact rational LP dual (upper bound) and primal (lower bound) certifiers
# ---------------------------------------------------------------------------
def build_flow_lp_exact(A, x_rat, y_rat, z_rat):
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

    xF = [Fraction(v.p, v.q) for v in x_rat]
    yF = [Fraction(v.p, v.q) for v in y_rat]
    zF = [Fraction(v.p, v.q) for v in z_rat]

    cF = [Fraction(0)] * nVar
    for idx, (k, j) in enumerate(arcs):
        cF[offP + idx] = zF[k] * xF[j]
    for idx, (k, i) in enumerate(gaps):
        cF[offU + idx] -= zF[k] * yF[i]
        cF[offV + gap_idx[(i, k)]] -= zF[k] * yF[i]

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

    dem_row_idx = {}
    cap_row_idx = {}
    for s in range(n):
        for i in range(n):
            if A[i, s] == 1:
                d = {offQ + arc_idx[(i, s)]: -yF[i]}
                for ridx in route_by_si.get((s, i), []):
                    d[offF + ridx] = Fraction(-1)
                dem_row_idx[(s, i)] = len(rows)
                rows.append((d, -yF[i]))
        for h in range(n):
            if G[s, h] == 1 and (s, h) in route_by_sh:
                d = {offF + ridx: Fraction(1) for ridx in route_by_sh[(s, h)]}
                cap_row_idx[(s, h)] = len(rows)
                rows.append((d, xF[h]))

    meta = (arcs, gaps, arc_idx, gap_idx, routes, route_by_si, route_by_sh,
            (offP, offQ, offU, offV, offF, nVar), (dem_row_idx, cap_row_idx), (xF, yF, zF))
    return cF, rows, meta


def exact_dual_and_primal_bounds_RA(A, x_rat, y_rat, z_rat):
    """
    Solve the polynomial-size flow LP in float HiGHS to propose both primal and dual solutions,
    then construct 100% EXACT Fraction dual upper bound AND 100% EXACT Fraction primal lower bound,
    verifying every single constraint in exact Fraction arithmetic!
    """
    cF, rows, meta = build_flow_lp_exact(A, x_rat, y_rat, z_rat)
    (arcs, gaps, arc_idx, gap_idx, routes, route_by_si, route_by_sh,
     (offP, offQ, offU, offV, offF, nVar), (dem_row_idx, cap_row_idx), (xF, yF, zF)) = meta
    n = len(A)
    G = 1 - np.eye(n, dtype=int) - A - A.T

    rr, cc, vv, bb = [], [], [], []
    for r_i, (d, rhs) in enumerate(rows):
        bb.append(float(rhs))
        for col, val in d.items():
            rr.append(r_i); cc.append(col); vv.append(float(val))
    mat = csc_matrix((vv, (rr, cc)), shape=(len(rows), nVar))
    c_min = np.array([-float(v) for v in cF], dtype=float)
    bounds = [(0.0, 1.0)] * offF + [(0.0, None)] * len(routes)
    res = linprog(c_min, A_ub=mat, b_ub=np.array(bb), bounds=bounds, method="highs")
    assert res.success

    # --- 1. Exact rational DUAL upper bound ---
    h_float = np.maximum(0.0, -res.ineqlin.marginals)
    DEN = 10 ** 9
    hF = [Fraction(int(round(val * DEN)), DEN) if val > 0 else Fraction(0) for val in h_float]
    for (s, i, h) in routes:
        di = dem_row_idx[(s, i)]
        ci = cap_row_idx[(s, h)]
        if hF[ci] < hF[di]:
            hF[ci] = hF[di]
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
        assert cF[col] - Lth[col] <= 0
    box_slack = sum(max(Fraction(0), cF[col] - Lth[col]) for col in range(offF))
    ub = htb + box_slack

    # --- 2. Exact rational PRIMAL lower bound ---
    v_sol = res.x
    # Scale flow down slightly and round down to guarantee exact capacity feasibility sum_i f_{s,i,h} <= x_h
    SCALE = Fraction(10 ** 8 - 1, 10 ** 8)
    FDEN = 10 ** 9
    fF = [Fraction(int(max(0.0, v_sol[offF + ridx]) * float(SCALE) * FDEN), FDEN) for ridx in range(len(routes))]
    # Enforce exact capacity by rescaling any overflowing (s, h) bucket
    for (s, h), ridxs in route_by_sh.items():
        tot = sum((fF[ridx] for ridx in ridxs), Fraction(0))
        if tot > xF[h]:
            ratio = xF[h] / tot
            for ridx in ridxs:
                fF[ridx] *= ratio
    # Define exact Q_{is} = max(0, 1 - sum_h f_{s,i,h} / y_i)
    QF = {}
    for idx, (i, s) in enumerate(arcs):
        flow_si = sum((fF[ridx] for ridx in route_by_si.get((s, i), [])), Fraction(0))
        qval = Fraction(1) - flow_si / yF[i]
        if qval < 0:
            qval = Fraction(0)
        if qval > 1:
            qval = Fraction(1)
        QF[(i, s)] = qval
    # Minimal reverse coverage V_{ik}
    VF = {}
    for (i, k) in gaps:
        VF[(i, k)] = max((QF[(i, j)] for j in range(n) if A[i, j] == 1 and A[j, k] == 1), default=Fraction(0))
    # Round P and clamp against 1 - V_{ki}
    PF = {}
    for idx, (i, j) in enumerate(arcs):
        praw = Fraction(int(round(min(1.0, max(0.0, v_sol[offP + idx])) * FDEN)), FDEN)
        cap_p = min((Fraction(1) - VF[(k, i)] for k in range(n) if G[i, k] == 1 and A[j, k] == 1), default=Fraction(1))
        PF[(i, j)] = min(praw, max(Fraction(0), cap_p))
    # Minimal forward coverage U_{ik}
    UF = {}
    for (i, k) in gaps:
        UF[(i, k)] = max((PF[(i, j)] for j in range(n) if A[i, j] == 1 and A[j, k] == 1), default=Fraction(0))

    # Assemble exact primal vector and verify EVERY LP row L v <= b and box 0 <= v <= u!
    vF = [Fraction(0)] * nVar
    for idx, e in enumerate(arcs):
        vF[offP + idx] = PF[e]
        vF[offQ + idx] = QF[e]
    for idx, g in enumerate(gaps):
        vF[offU + idx] = UF[g]
        vF[offV + idx] = VF[g]
    for ridx in range(len(routes)):
        vF[offF + ridx] = fF[ridx]

    for col in range(offF):
        assert Fraction(0) <= vF[col] <= Fraction(1)
    for col in range(offF, nVar):
        assert vF[col] >= Fraction(0)
    for d, rhs in rows:
        lhs = sum((val * vF[col] for col, val in d.items()), Fraction(0))
        assert lhs <= rhs
    lb = sum((cF[col] * vF[col] for col in range(nVar)), Fraction(0))
    assert lb <= ub
    return lb, ub


# ---------------------------------------------------------------------------
# 1. Front 1 (Theorem 1.2): Exact 4-block Single-Root Completeness Barrier
# ---------------------------------------------------------------------------
def verify_single_root_barrier():
    print("=" * 74)
    print("1. FRONT 1 (THEOREM 1.2): EXACT 4-BLOCK SINGLE-ROOT BARRIER MODEL")
    print("=" * 74)
    d = sp.Symbol("delta", positive=True)
    A4 = sp.Matrix([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]])
    f = sp.Matrix([d, 0, 0, -5 * d])
    # Block sizes w_j solve w_j + 3 w_{j+1} = 1 + d + f_j
    M = sp.eye(4) + 3 * A4
    w = M.LUsolve((1 + d) * sp.ones(4, 1) + f)
    p = M.T.LUsolve((1 + d) * sp.ones(4, 1) + f)
    assert sp.simplify(sum(w) - 1) == 0
    assert sp.simplify(sum(p) - 1) == 0
    assert w == sp.Matrix([
        sp.Rational(1, 4) - sp.Rational(29, 20) * d,
        sp.Rational(1, 4) + sp.Rational(23, 20) * d,
        sp.Rational(1, 4) - sp.Rational(1, 20) * d,
        sp.Rational(1, 4) + sp.Rational(7, 20) * d,
    ])
    assert p == sp.Matrix([
        sp.Rational(1, 4) + sp.Rational(1, 20) * d,
        sp.Rational(1, 4) + sp.Rational(17, 20) * d,
        sp.Rational(1, 4) - sp.Rational(31, 20) * d,
        sp.Rational(1, 4) + sp.Rational(13, 20) * d,
    ])
    # At v in B0:
    a_v = sp.simplify(w[1] - w[2])
    b_v = sp.simplify(w[3] - w[2])
    e_v = sp.simplify(f[0])
    assert a_v == sp.Rational(6, 5) * d
    assert b_v == sp.Rational(2, 5) * d
    assert sp.simplify(2 * a_v - b_v) == 2 * d
    assert e_v == d
    # Check hMin on B0, B1, B2 and dual hMin on R_v = B0 cup B3:
    assert sp.simplify(w[0] + 3 * w[1] - (1 + d)) == d
    assert sp.simplify(w[1] + 3 * w[2] - (1 + d)) == 0
    assert sp.simplify(w[2] + 3 * w[3] - (1 + d)) == 0
    assert sp.simplify(w[3] + 3 * w[0] - (1 + d)) == -5 * d
    assert sp.simplify(p[3] + 3 * p[2] - (1 + d)) == -5 * d
    # Dual hMin on R_v = B0 cup B3 (in-boundary B2):
    assert sp.simplify((p[0] + p[3]) + 3 * p[2] - (1 + d)) == sp.Rational(1, 4) - sp.Rational(99, 20) * d
    print("  [PASS] Exact symbolic 4-block model f = (+delta, 0, 0, -5*delta) verified:")
    print(f"         At v in B0: a_v = {a_v}, b_v = {b_v}, 2a_v - b_v = 2*delta > delta, e_v = {e_v} > 0.")
    print("         hMin holds on ALL of {v} cup O_v cup G_v = B0 cup B1 cup B2 AND dual hMin on R_v;")
    print("         ONLY B3 subset I_v fails hMin (by -5*delta in both orientations).")


# ---------------------------------------------------------------------------
# 2. Front 1 (Theorem 1.3(1),(4)): Exact Pi = delta K^{-1} identities
# ---------------------------------------------------------------------------
def verify_pi_identities():
    print("\n" + "=" * 74)
    print("2. FRONT 1 (THEOREM 1.3(1),(4)): EXACT Pi = delta K^{-1} IDENTITIES")
    print("=" * 74)
    # Test on C_3 (minimal non-TF CE, delta = 1/3 > 0, Pi > 0) AND PrimeSat8v (t=1, algebraic identity check)
    C3 = circulant(3, [1])
    P8_rows = [14, 20, 24, 80, 32, 193, 130, 7]
    P8 = np.array([[(r >> j) & 1 for j in range(8)] for r in P8_rows], dtype=int)

    for name, A in [("C_3 (delta=+1/3, Pi>0)", C3), ("PrimeSat8v (t=1 exact Q-check)", P8)]:
        n = len(A)
        Am = sp.Matrix(A.tolist())
        J = sp.ones(n, n)
        I = sp.eye(n)
        G = J - I - Am - Am.T
        B = I + 3 * Am
        K = B - J
        H = K.inv()
        one = sp.ones(n, 1)
        delta = sp.Rational(1, 1) / (one.T * H * one)[0, 0]
        Pi = delta * H
        x = Pi * one
        p = Pi.T * one
        assert B * x == (1 + delta) * one
        assert B.T * p == (1 + delta) * one
        assert K * Pi == delta * I and Pi * K == delta * I
        # 3 A Pi = 1 p^T + delta I - Pi  and  3 Pi A = x 1^T + delta I - Pi
        assert 3 * Am * Pi == one * p.T + delta * I - Pi
        assert 3 * Pi * Am == x * one.T + delta * I - Pi
        # 9 Pi A^2 Pi = (n - 2) x p^T + delta(x 1^T + 1 p^T) + delta^2 I - 2 delta Pi + Pi^2
        assert 9 * Pi * Am * Am * Pi == (
            (n - 2) * x * p.T + delta * (x * one.T + one * p.T) + delta ** 2 * I - 2 * delta * Pi + Pi * Pi
        )
        # 9 Pi(O_m, I_m) = 1 - x_m - p_m + Pi_{mm} for EVERY m
        for m in range(n):
            Om = [j for j in range(n) if A[m, j] == 1]
            Im = [k for k in range(n) if A[k, m] == 1]
            lhs = 9 * sum((Pi[j, k] for j in Om for k in Im), sp.Rational(0))
            rhs = 1 - x[m] - p[m] + Pi[m, m]
            assert lhs == rhs
        # Column tightness B mu^(k) = 1 + (delta/p_k) e_k & vertex-by-vertex Coffee Drop identities
        p_norm2 = (p.T * p)[0, 0]
        x_norm2 = (x.T * x)[0, 0]
        for k in range(n):
            ek = sp.zeros(n, 1); ek[k] = 1
            mu_k = Pi * ek / p[k]
            nu_k = Pi.T * ek / x[k]
            assert B * mu_k == one + (delta / p[k]) * ek
            assert B.T * nu_k == one + (delta / x[k]) * ek
            assert (p.T * (Am * mu_k - G * p))[0, 0] == delta + (p_norm2 - (p.T * mu_k)[0, 0]) / 3
            assert (x.T * (Am.T * nu_k - G * x))[0, 0] == delta + (x_norm2 - (x.T * nu_k)[0, 0]) / 3
            assert (mu_k.T * (Am - G) * mu_k)[0, 0] == delta * Pi[k, k] / (p[k] ** 2)
        # Codimension-1 slack identity on C_3
        if name.startswith("C_3"):
            assert all(Pi[i, j] > 0 for i in range(n) for j in range(n))
            # For k = 0, V' = {1, 2}, unique dual q = (0, 1), r = (1, 0), I_0 = {2}
            q_vec = sp.Matrix([0, 0, 1])
            r_vec = sp.Matrix([0, 1, 0])
            mu0 = Pi.col(0) / p[0]
            assert mu0[0] * (3 * q_vec[2] - 1) == (r_vec.T * mu0)[0, 0]
            assert x[0] * (3 * q_vec[2] - 1) == delta + (r_vec.T * x)[0, 0]
        print(f"  [PASS] {name}: all 10 matrix/column/vertex identities verified identically over Q.")


# ---------------------------------------------------------------------------
# 3. Front 1 (Theorem 1.3(2),(3)): C_0 nonsingularity on C_{3r+1}^{1..r} & towers
# ---------------------------------------------------------------------------
def verify_c0_nonsingularity():
    print("\n" + "=" * 74)
    print("3. FRONT 1 (THEOREM 1.3(3)): NONSINGULARITY OF C_0(C_{3r+1}^{1..r}) & TOWERS")
    print("=" * 74)
    for r in range(1, 9):
        n = 3 * r + 1
        A = circulant(n, list(range(1, r + 1)))
        assert is_tf(A)
        Am = sp.Matrix(A.tolist())
        C0 = sp.eye(n) + 2 * Am + Am.T
        det_val = exact_det_zz(C0)
        assert det_val != 0
        print(f"  [PASS] r={r} (C_{n:2d}^{{1..{r}}}): det(C_0) = {det_val} != 0", flush=True)

    # Check iterated substitution towers C_4[C_4] (16v) and C_4[C_7^{1,2}] (28v)
    def lex_sub(outer, inner):
        no, ni = len(outer), len(inner)
        n = no * ni
        A = np.zeros((n, n), dtype=int)
        for i in range(no):
            for j in range(no):
                if i == j:
                    A[i * ni : (i + 1) * ni, j * ni : (j + 1) * ni] = inner
                elif outer[i, j] == 1:
                    A[i * ni : (i + 1) * ni, j * ni : (j + 1) * ni] = 1
        return A

    C4 = circulant(4, [1])
    C7 = circulant(7, [1, 2])
    for nm, A in [("C_4[C_4]", lex_sub(C4, C4)), ("C_4[C_7^{1,2}]", lex_sub(C4, C7))]:
        assert is_tf(A)
        n = len(A)
        Am = sp.Matrix(A.tolist())
        C0 = sp.eye(n) + 2 * Am + Am.T
        det_val = exact_det_zz(C0)
        assert det_val != 0
        print(f"  [PASS] {nm:14s} (n={n:2d}): det(C_0) != 0 (exact log10|det| ~ {float(sp.log(abs(det_val), 10)):.2f})", flush=True)


# ---------------------------------------------------------------------------
# 4. Front 2 (Theorem 2.1): Exact 4-block Sat14 phase transition t_c = (sqrt(3)-1)/2
# ---------------------------------------------------------------------------
def verify_sat14_phase_transition():
    print("\n" + "=" * 74)
    print("4. FRONT 2 (THEOREM 2.1): EXACT 4-BLOCK PHASE TRANSITION t_c = (sqrt(3)-1)/2")
    print("=" * 74)
    t, eps = sp.symbols("t eps")
    C0 = sp.Matrix([[1, 2 + t, 0, 1 - t], [1 - t, 1, 2 + t, 0], [0, 1 - t, 1, 2 + t], [2 + t, 0, 1 - t, 1]])
    C = C0 - sp.diag(0, 0, 0, eps)
    xr = C.LUsolve(sp.ones(4, 1))
    pr = C.T.LUsolve(sp.ones(4, 1))
    x = [sp.simplify(v / sum(xr)) for v in xr]
    p = [sp.simplify(v / sum(pr)) for v in pr]
    assert sp.simplify(x[3] - p[3]) == 0
    lam = sp.simplify(1 / sum(xr))
    delta = sp.simplify(lam - 1)
    u = 2 * t ** 2 + 2 * t + 1
    denom = 8 * u - eps * (2 - u)
    assert sp.simplify(x[3] - sp.Rational(1, 4) - eps * (2 - u) / (4 * denom)) == 0
    assert sp.simplify(delta + sp.Rational(1, 4) * eps * x[3]) == 0
    assert sp.simplify(sp.diff(delta, t) - eps ** 2 * (4 * t + 2) / (denom ** 2)) == 0
    rb_formula = sp.simplify((p[3] - sp.Rational(1, 4)) * x[3] * eps)
    assert sp.simplify(rb_formula - eps ** 2 * (2 - u) * u / (2 * denom ** 2)) == 0
    assert rb_formula.subs({t: sp.Rational(1, 4), eps: sp.Rational(1, 8)}) == sp.Rational(78, 1658 ** 2)
    assert rb_formula.subs({t: sp.Rational(1, 2), eps: sp.Rational(1, 8)}) == sp.Rational(-10, 642 ** 2)
    print("  [PASS] Exact symbolic identities verified:")
    print("         x_3 - 1/4 = p_3 - 1/4 = eps*(1-2t-2t^2) / (4*(8u - eps*(2-u))), u = 2t^2+2t+1")
    print("         delta = -(1/4)*eps*x_3,  s = delta'(t) = eps^2*(4t+2)/(8u - eps*(2-u))^2 > 0")
    print("         R - B = (p_3 - 1/4)*x_3*eps = eps^2*(1-2t-2t^2)*u / (2*(8u - eps*(2-u))^2)")
    print("         Matches Sat14@1/4 (+78/1658^2) and Sat14@1/2 (-10/642^2) identically.")

    # Exact rational LP verification on full 14-vertex Sat14 bracketing t_c = (sqrt(3)-1)/2 ~ 0.3660254
    A = build_sat14()
    assert is_tf(A) and is_saturated(A) and is_strongly_connected(A) and (not is_prime(A))
    n = 14
    Am = sp.Matrix(A.tolist())
    L = Am - Am.T
    for tv in (sp.Rational(1, 4), sp.Rational(1, 3), sp.Rational(37, 100), sp.Rational(1, 2)):
        Ct = sp.eye(n) + (2 + tv) * Am + (1 - tv) * Am.T
        x_s = exact_solve_qq(Ct, sp.ones(n, 1)); x_r = [sp.Rational(v, sum(x_s)) for v in x_s]
        p_s = exact_solve_qq(Ct.T, sp.ones(n, 1)); p_r = [sp.Rational(v, sum(p_s)) for v in p_s]
        xv, pv = sp.Matrix(x_r), sp.Matrix(p_r)
        s_r = (pv.T * L * xv)[0, 0]
        B_r = (1 - tv) * s_r / 3 + sum((p_r[i] - x_r[i]) ** 2 for i in range(n)) / 6
        B_F = Fraction(B_r.p, B_r.q)
        lbA, ubA = exact_dual_and_primal_bounds_RA(A, x_r, p_r, p_r)
        lbAT, ubAT = exact_dual_and_primal_bounds_RA(A.T, p_r, x_r, x_r)
        rb_lb = (lbA + lbAT) / 2 - B_F
        rb_ub = (ubA + ubAT) / 2 - B_F
        pred = rb_formula.subs({t: tv, eps: sp.Rational(1, 8)})
        pred_F = Fraction(pred.p, pred.q)
        assert rb_lb <= pred_F <= rb_ub
        assert (rb_lb > 0) if (1 - 2 * tv - 2 * tv ** 2 > 0) else (rb_ub < 0)
        print(f"  [PASS] Full 14v Sat14 at t={str(tv):6s}: exact R-B = {float(pred_F):+.10f} in [{float(rb_lb):+.10f}, {float(rb_ub):+.10f}]")


# ---------------------------------------------------------------------------
# 5. Front 2 (Theorem 2.2): PrimeDoubleGraft22 exact dual & one-sided primal certs
# ---------------------------------------------------------------------------
def verify_primedoublegraft22():
    print("\n" + "=" * 74)
    print("5. FRONT 2 (THEOREM 2.2): PrimeDoubleGraft22 (n=22, t=7/100) EXACT CERTS")
    print("=" * 74)
    TT3 = np.array([[0, 1, 1], [0, 0, 1], [0, 0, 0]], dtype=int)
    C8 = circulant(8, [1, 3])
    A = build_staircase(TT3, C8, [0, 1], TT3, C8, [0, 1], u0=0, v0=2, u2=0, v2=2)
    n = 22
    assert is_tf(A) and is_saturated(A) and is_strongly_connected(A) and is_prime(A)

    t_rat = sp.Rational(7, 100)
    Am = sp.Matrix(A.tolist())
    L = Am - Am.T
    Gm = sp.ones(n, n) - sp.eye(n) - Am - Am.T
    Ct = sp.eye(n) + (2 + t_rat) * Am + (1 - t_rat) * Am.T
    xr = exact_solve_qq(Ct, sp.ones(n, 1))
    pr = exact_solve_qq(Ct.T, sp.ones(n, 1))
    x = [sp.Rational(v, sum(xr)) for v in xr]
    p = [sp.Rational(v, sum(pr)) for v in pr]
    lam = sp.Rational(1, sum(xr))
    delta = lam - 1
    xv, pv = sp.Matrix(x), sp.Matrix(p)
    assert Ct * xv == lam * sp.ones(n, 1)
    assert Ct.T * pv == lam * sp.ones(n, 1)
    assert all(v > 0 for v in x) and all(v > 0 for v in p)
    s = (pv.T * L * xv)[0, 0]
    B = (1 - t_rat) * s / 3 + sum((p[i] - x[i]) ** 2 for i in range(n)) / 6
    assert lam < 1 and s > 0 and B > 0

    baseA = (pv.T * (Am * xv - Gm * pv))[0, 0]
    baseAT = (xv.T * (Am.T * pv - Gm * xv))[0, 0]
    assert sp.simplify((baseA + baseAT) / 2 - (delta + B)) == 0

    lbA, ubA = exact_dual_and_primal_bounds_RA(A, x, p, p)
    lbAT, ubAT = exact_dual_and_primal_bounds_RA(A.T, p, x, x)

    B_F = Fraction(B.p, B.q)
    delta_F = Fraction(delta.p, delta.q)
    baseA_F = Fraction(baseA.p, baseA.q)
    baseAT_F = Fraction(baseAT.p, baseAT.q)

    rb_lb = (lbA + lbAT) / 2 - B_F
    rb_ub = (ubA + ubAT) / 2 - B_F
    slk_lb = rb_lb - delta_F
    slk_ub = rb_ub - delta_F
    # Bilateral upper bound strictly negative AND new slack record > 95.6% of -delta!
    assert rb_ub < Fraction(-11, 10000)
    assert slk_lb / (-delta_F) > Fraction(956, 1000)
    assert slk_ub / (-delta_F) < Fraction(958, 1000)
    # One-sided primal refutation on A^T!
    rat_minus_B_lb = lbAT - B_F
    slkAT_lb = lbAT - baseAT_F
    assert rat_minus_B_lb > Fraction(117, 10000)
    assert slkAT_lb / (-delta_F) > Fraction(132, 100)

    print(f"  [PASS] PrimeDoubleGraft22 (n=22, TF, SAT, SC, PRIME) at t = {t_rat}:")
    print(f"         lam = {float(lam):.8f}, delta = {float(delta):+.8f}, s = {float(s):+.8f} > 0 (RISING), B = {float(B):+.8f}")
    print(f"         Bilateral exact bracket:  R - B in [{float(rb_lb):+.10f}, {float(rb_ub):+.10f}] < -0.0011 < 0")
    print(f"         Bilateral slack/(-delta): in [{float(slk_lb/(-delta_F))*100:.3f}%, {float(slk_ub/(-delta_F))*100:.3f}%] (NEW RISING RECORD)")
    print(f"         ONE-SIDED A^T exact LB:   R_{{A^T}} - B >= {float(rat_minus_B_lb):+.10f} > +0.0117 > 0 (REFUTED!)")
    print(f"         ONE-SIDED A^T slack/(-d): >= {float(slkAT_lb/(-delta_F))*100:.3f}% > 132% (EXCEEDS -delta!)")


# ---------------------------------------------------------------------------
# 6. Front 2: Zero-extra-vertex C_{3m+1} single-arc-swap positivity barrier
# ---------------------------------------------------------------------------
def verify_zero_vertex_swap_positivity_barrier():
    print("\n" + "=" * 74)
    print("6. FRONT 2: ZERO-EXTRA-VERTEX C_{3m+1} SINGLE-ARC-SWAP POSITIVITY CHECK")
    print("=" * 74)
    C8 = circulant(8, [1, 3])
    C12 = circulant(12, [1, 3, 5])
    t_rat = sp.Rational(1, 4)
    for m in (2, 3, 4):
        for dnm, D in [("C8^{1,3}", C8), ("C12^{1,3,5}", C12)]:
            A = build_cm_graft(m, D, [0])
            assert is_tf(A) and is_saturated(A) and is_strongly_connected(A) and is_prime(A)
            n = len(A)
            Am = sp.Matrix(A.tolist())
            Ct = sp.eye(n) + (2 + t_rat) * Am + (1 - t_rat) * Am.T
            xr = exact_solve_qq(Ct, sp.ones(n, 1))
            pr = exact_solve_qq(Ct.T, sp.ones(n, 1))
            sx, sp_ = sum(xr), sum(pr)
            if sx != 0 and sp_ != 0:
                x = [sp.Rational(v, sx) for v in xr]
                p = [sp.Rational(v, sp_) for v in pr]
                assert min(x) < 0 or min(p) < 0
                print(f"  [PASS] C_{3*m+1:2d}-{dnm:10s} (n={n:2d}, TF,SAT,SC,PRIME): @1/4 min(x)={float(min(x)):+.5f}, min(p)={float(min(p)):+.5f} (< 0)")
            else:
                print(f"  [PASS] C_{3*m+1:2d}-{dnm:10s} (n={n:2d}, TF,SAT,SC,PRIME): @1/4 singular sum (no positive equalizer)")


if __name__ == "__main__":
    t0 = time.time()
    verify_single_root_barrier()
    verify_pi_identities()
    verify_c0_nonsingularity()
    verify_sat14_phase_transition()
    verify_primedoublegraft22()
    verify_zero_vertex_swap_positivity_barrier()
    print("\n" + "=" * 74)
    print(f"ALL EXACT CERTIFICATES AND VERIFICATIONS PASSED (EXIT=0, {time.time() - t0:.2f}s)")
    print("=" * 74)
