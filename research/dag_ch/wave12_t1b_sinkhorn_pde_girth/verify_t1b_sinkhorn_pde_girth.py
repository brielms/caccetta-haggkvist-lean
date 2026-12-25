#!/usr/bin/env python3
"""
Wave 12 Slot 1B — Standalone Verification Suite
Target 1 (pi-Weighted Sinkhorn Conj B6) — Angle B:
  Sinkhorn-Schrodinger beta-Flow PDE, Multiplicative Girth-Exclusion,
  Perron-Frobenius Max-Marginal Repair, & Stationary SNC (q=2 All-beta Analysis)

Run from repository root:
  python -u -B -W error research/dag_ch/wave12_t1b_sinkhorn_pde_girth/verify_t1b_sinkhorn_pde_girth.py

Zero external file I/O. Uses exact fractions.Fraction for exact rational witnesses
and NumPy/SciPy (damped-Newton Sinkhorn, exact beta-flow ODE, Gauss-Kronrod
quadrature, HiGHS LP) with np.seterr(all="raise"). Exits 0 with 0 warnings.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations
import math
import time
import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog

np.seterr(all="raise")


# =============================================================================
# 0. Exact Rational Linear Algebra & Digraph Builders
# =============================================================================

def solve_exact_fraction_linear(M, rhs):
    """Exact Gaussian elimination over Q (fractions.Fraction)."""
    n = len(M)
    Aug = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if Aug[r][col] != 0)
        Aug[col], Aug[piv] = Aug[piv], Aug[col]
        pv = Aug[col][col]
        Aug[col] = [v / pv for v in Aug[col]]
        for r in range(n):
            if r != col and Aug[r][col] != 0:
                f = Aug[r][col]
                Aug[r] = [Aug[r][c] - f * Aug[col][c] for c in range(n + 1)]
    return [Aug[i][n] for i in range(n)]


def exact_stationary_pi_fraction(W_int):
    """Exact rational stationary distribution for nonnegative integer transition matrix W_int."""
    m = len(W_int)
    row_sums = [sum(row) for row in W_int]
    M = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    for i in range(m):
        for j in range(m):
            M[j][i] += Fraction(W_int[i][j], row_sums[i])
    for i in range(m):
        M[i][i] -= Fraction(1)
    M[m - 1] = [Fraction(1) for _ in range(m)]
    rhs = [Fraction(0)] * (m - 1) + [Fraction(1)]
    p = solve_exact_fraction_linear(M, rhs)
    assert all(v > 0 for v in p) and sum(p) == 1
    # Verify exact stationarity p^T P = p^T
    for j in range(m):
        lhs = sum(p[i] * Fraction(W_int[i][j], row_sums[i]) for i in range(m))
        assert lhs == p[j]
    return p


def circulant(n, steps):
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def lex_sub(outer_A, blocks):
    k = outer_A.shape[0]
    offs = [0]
    for b in blocks:
        offs.append(offs[-1] + b.shape[0])
    A = np.zeros((offs[-1], offs[-1]), dtype=np.int8)
    for i in range(k):
        A[offs[i]:offs[i + 1], offs[i]:offs[i + 1]] = blocks[i]
        for j in range(k):
            if outer_A[i, j]:
                A[offs[i]:offs[i + 1], offs[j]:offs[j + 1]] = 1
    return A


def blowup_unweighted(A, mults):
    offs = np.cumsum([0] + list(mults))
    B = np.zeros((int(offs[-1]), int(offs[-1])), dtype=np.int8)
    for i in range(A.shape[0]):
        for j in range(A.shape[0]):
            if A[i, j]:
                B[offs[i]:offs[i + 1], offs[j]:offs[j + 1]] = 1
    return B


def from_bitrows(rows):
    n = len(rows)
    A = np.zeros((n, n), dtype=np.int8)
    for i, s in enumerate(rows):
        for j, ch in enumerate(s):
            if ch == "1":
                A[i, j] = 1
    return A


def build_d21(k, h):
    n = 3 * h
    A = np.zeros((n, n), dtype=np.int8)
    for a in range(h):
        E, F, L = 3 * a, 3 * a + 1, 3 * a + 2
        A[E, F] = 1
        A[F, L] = 1
        for s in range(1, k + 1):
            b = (a + s) % h
            for u in (E, F, L):
                for v in (3 * b, 3 * b + 1, 3 * b + 2):
                    if u == E and v == 3 * b + 2:
                        continue
                    A[u, v] = 1
    return A


def build_Wd_L(d, L):
    blocks = [
        np.zeros((d - 1, d - 1), dtype=np.int8) if i % 2 == 0 else circulant(d, [1])
        for i in range(2 * L)
    ]
    return lex_sub(circulant(2 * L, [1]), blocks)


def build_clone_non_eulerian(base_n, steps):
    base = circulant(base_n, steps)
    A = np.zeros((base_n + 1, base_n + 1), dtype=np.int8)
    A[:base_n, :base_n] = base
    for s in steps:
        A[base_n, s % base_n] = 1
    src = (base_n - steps[-1]) % base_n
    assert A[src, 0] == 1
    A[src, 0] = 0
    A[src, base_n] = 1
    return A


def build_tt_fb(d):
    m = 2 * d
    n = m + d
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(m):
        for j in range(i + 1, m):
            A[i, j] = 1
    for i in range(d, m):
        for k in range(d - (m - 1 - i)):
            A[i, m + k] = 1
    for g in range(d):
        for j in range(d):
            A[m + g, j] = 1
    return A


def build_greedy_cap_tt_block(k, m):
    """Exact m x m lumped multiplicity matrix W for C_{qk+1}^{1..k}[Greedy-Cap-TT_m], d = k*m."""
    d = k * m
    W = np.zeros((m, m), dtype=int)
    for i in range(m):
        rem = d
        for j in range(m - 1, -1, -1):
            cap = k + 1 if j > i else k
            take = min(cap, rem)
            W[i, j] = take
            rem -= take
        assert rem == 0
    return W


def build_full_greedy_cap_tt(q, k, m):
    """Exact (qk+1)*m-vertex, km-out-regular, strongly connected QFree(q) digraph."""
    L = q * k + 1
    N = L * m
    W = build_greedy_cap_tt_block(k, m)
    A = np.zeros((N, N), dtype=np.int8)
    for r in range(L):
        for i in range(m):
            u = r * m + i
            for j in range(m):
                w = int(W[i, j])
                if w == 0:
                    continue
                if j > i:
                    ext = min(w, k)
                    for step in range(1, ext + 1):
                        A[u, ((r + step) % L) * m + j] = 1
                    if w > k:
                        A[u, r * m + j] = 1
                else:
                    for step in range(1, w + 1):
                        A[u, ((r + step) % L) * m + j] = 1
    return A


def is_strongly_connected(A):
    n = A.shape[0]
    for M in (A, A.T):
        seen = [False] * n
        seen[0] = True
        st = [0]
        cnt = 1
        while st:
            u = st.pop()
            for v in np.flatnonzero(M[u]):
                vi = int(v)
                if not seen[vi]:
                    seen[vi] = True
                    cnt += 1
                    st.append(vi)
        if cnt < n:
            return False
    return True


def is_qfree(A, q):
    if np.any(np.diag(A) != 0):
        return False
    P = A.astype(np.int64)
    Pk = P.copy()
    for _ in range(2, q + 1):
        Pk = (Pk @ P > 0).astype(np.int64)
        if np.any(np.diag(Pk) != 0):
            return False
    return True


def is_tt_free(A):
    return not np.any(((A.astype(np.int64) @ A.astype(np.int64)) > 0) & (A > 0))


def shortest_path_matrix(A):
    n = A.shape[0]
    D = np.full((n, n), -1, dtype=np.int32)
    adj = [np.flatnonzero(A[i]) for i in range(n)]
    for s in range(n):
        D[s, s] = 0
        q_bfs = deque([s])
        while q_bfs:
            u = q_bfs.popleft()
            du = D[s, u] + 1
            for v in adj[u]:
                vi = int(v)
                if D[s, vi] == -1:
                    D[s, vi] = du
                    q_bfs.append(vi)
    return D


def stationary_pi(A):
    n = A.shape[0]
    P = A.astype(float) / A.sum(axis=1, keepdims=True)
    M = P.T - np.eye(n)
    M[-1, :] = 1.0
    rhs = np.zeros(n)
    rhs[-1] = 1.0
    try:
        pi = np.linalg.solve(M, rhs)
        if np.all(pi > 1e-15):
            return pi / np.sum(pi)
    except np.linalg.LinAlgError:
        pass
    evals, evecs = np.linalg.eig(P.T)
    idx = int(np.argmin(np.abs(evals - 1.0)))
    pi = np.abs(evecs[:, idx].real)
    return pi / np.sum(pi)


def n2_counts(A):
    A2 = (A.astype(np.int32) @ A.astype(np.int32)) > 0
    np.fill_diagonal(A2, False)
    return (A2 & (A == 0)).sum(axis=1).astype(float)


# =============================================================================
# 1. Damped-Newton Sinkhorn, Exact beta-Flow ODE, & Perron-Frobenius Engines
# =============================================================================

def sinkhorn_newton(D, beta, x, tol=1e-13, max_iter=90):
    """Damped-Newton solver for S_ij = exp(u_i + v_j - beta D_ij), S 1 = S^T 1 = x."""
    n = D.shape[0]
    xv = np.asarray(x, dtype=float)
    log_x = np.log(xv)
    if beta == 0.0:
        S = np.outer(xv, xv)
        return S, xv.copy(), np.ones(n), log_x.copy(), log_x.copy()
    M = -beta * D.astype(float)
    u = 0.5 * log_x
    v = 0.5 * log_x
    for _ in range(6):
        mv = M + v[None, :]
        mr = np.max(mv, axis=1)
        u = log_x - (mr + np.log(np.sum(np.exp(mv - mr[:, None]), axis=1)))
        mu = M + u[:, None]
        mc = np.max(mu, axis=0)
        v = log_x - (mc + np.log(np.sum(np.exp(mu - mc[None, :]), axis=0)))
        sh = 0.5 * (float(np.mean(u)) - float(np.mean(v)))
        u -= sh
        v += sh

    def dual_obj(uu, vv):
        return float(np.sum(np.exp(M + uu[:, None] + vv[None, :]))) - float(np.dot(xv, uu + vv))

    for _ in range(max_iter):
        S = np.exp(M + u[:, None] + v[None, :])
        rs = S.sum(axis=1)
        cs = S.sum(axis=0)
        gu = rs - xv
        gv = cs - xv
        if max(float(np.max(np.abs(gu))), float(np.max(np.abs(gv)))) < tol:
            break
        H = np.zeros((2 * n, 2 * n), dtype=float)
        H[:n, :n] = np.diag(rs)
        H[n:, n:] = np.diag(cs)
        H[:n, n:] = S
        H[n:, :n] = S.T
        H[n, n] += float(xv[0])
        rhs = -np.concatenate([gu, gv])
        try:
            step = np.linalg.solve(H, rhs)
        except np.linalg.LinAlgError:
            H += 1e-10 * np.eye(2 * n)
            step = np.linalg.solve(H, rhs)
        du, dv = step[:n], step[n:]
        f0 = dual_obj(u, v)
        slope = float(np.dot(gu, du) + np.dot(gv, dv))
        alpha = 1.0
        while alpha > 1e-12:
            un = u + alpha * du
            vn = v + alpha * dv
            if float(np.max(M + un[:, None] + vn[None, :])) < 500.0:
                if dual_obj(un, vn) <= f0 + 1e-4 * alpha * slope + 1e-14 * abs(f0):
                    u, v = un, vn
                    break
            alpha *= 0.5
        sh = 0.5 * (float(np.mean(u)) - float(np.mean(v)))
        u -= sh
        v += sh
    S = np.exp(M + u[:, None] + v[None, :])
    log_p = 0.5 * (u + v)
    log_r = 0.5 * (u - v)
    log_r -= np.mean(log_r)
    return S, np.exp(log_p), np.exp(log_r), u, v


def phi_and_ode_derivs(D, S, x):
    """Exact Phi_Sink, dPhi/dbeta, d^2Phi/dbeta^2 via the Sinkhorn-Schrodinger beta-flow ODE."""
    n = D.shape[0]
    Df = D.astype(float)
    phi = -float(np.sum(x * np.log(np.diag(S) / x)))
    dphi = -float(np.sum(S * Df))
    H = np.zeros((2 * n + 1, 2 * n), dtype=float)
    H[:n, :n] = np.diag(x)
    H[n:2 * n, n:] = np.diag(x)
    H[:n, n:] = S
    H[n:2 * n, :n] = S.T
    H[2 * n, :n] = 1.0
    H[2 * n, n:] = -1.0
    rhs = np.concatenate([(S * Df).sum(axis=1), (S * Df).sum(axis=0), [0.0]])
    sol, _, _, _ = np.linalg.lstsq(H, rhs, rcond=None)
    du, dv = sol[:n], sol[n:]
    res = Df - du[:, None] - dv[None, :]
    d2phi = float(np.sum(S * res * res))
    return phi, dphi, d2phi, du, dv


def B_qd_derivs(q, d, beta):
    ms = np.arange(1, q + 1, dtype=float)
    em = np.exp(-ms * beta)
    Z = 1.0 + d * float(np.sum(em))
    m1 = d * float(np.sum(ms * em)) / Z
    m2 = d * float(np.sum(ms * ms * em)) / Z
    return math.log(Z), -m1, m2 - m1 * m1


def pf_eigensystem(D, beta):
    """Exact Perron-Frobenius eigenvalue, eigenvectors (l, r), Parry marginal, and rate for K=exp(-beta D)."""
    Df = D.astype(float)
    K = np.exp(-beta * Df)
    n = K.shape[0]
    r = np.ones(n, dtype=float) / n
    for _ in range(300):
        w = K @ r
        lam = float(np.sum(w))
        rn = w / lam
        if float(np.max(np.abs(rn - r))) < 1e-14:
            r = rn
            break
        r = rn
    l = np.ones(n, dtype=float) / n
    for _ in range(300):
        w = K.T @ l
        lam2 = float(np.sum(w))
        ln = w / lam2
        if float(np.max(np.abs(ln - l))) < 1e-14:
            l = ln
            break
        l = ln
    lr = float(l @ r)
    l /= lr
    lam = float(l @ (K @ r))
    x_pf = l * r
    x_pf /= np.sum(x_pf)
    S_pf = (l[:, None] * K * r[None, :]) / lam
    rate = float(np.sum(S_pf * Df))
    return math.log(lam), rate, x_pf, S_pf, l, r, lam


# =============================================================================
# Suite 1: Theorem T1 — beta-Flow PDE, Variance Curvature, & beta-Profile Anatomy
# =============================================================================

def verify_suite1_pde_and_anatomy():
    print("=" * 98)
    print("SUITE 1 (THM T1): SINKHORN-SCHRODINGER beta-FLOW PDE, VARIANCE CURVATURE & PROFILE ANATOMY")
    print("=" * 98)

    PRIME2 = from_bitrows((
        "0010100011", "0011000100", "0001110000", "0000010100", "0001011001",
        "0000001100", "0100000100", "1000000000", "0111011000", "0101011010",
    ))
    T4 = np.array([[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1], [1, 1, 0, 0]], dtype=np.int8)
    T8 = np.zeros((8, 8), dtype=np.int8)
    T8[:7, :7] = circulant(7, [1, 2, 3])
    for u in (0, 2, 4, 6):
        T8[u, 7] = 1
    for v in (1, 3, 5):
        T8[7, v] = 1

    # 1. Verify exact beta-flow ODE derivatives against central finite differences
    for lbl, A in [("C7+clone", build_clone_non_eulerian(7, [1, 2])), ("D21(1,4)", build_d21(1, 4)), ("T4", T4)]:
        D = shortest_path_matrix(A)
        pi = stationary_pi(A)
        b0 = 0.8
        eps = 1e-5
        S0, _, _, _, _ = sinkhorn_newton(D, b0, pi, tol=1e-14)
        p0, dp0, d2p0, _, _ = phi_and_ode_derivs(D, S0, pi)
        Sp, _, _, _, _ = sinkhorn_newton(D, b0 + eps, pi, tol=1e-14)
        Sm, _, _, _, _ = sinkhorn_newton(D, b0 - eps, pi, tol=1e-14)
        pp = -float(np.sum(pi * np.log(np.diag(Sp) / pi)))
        pm = -float(np.sum(pi * np.log(np.diag(Sm) / pi)))
        fd1 = (pp - pm) / (2.0 * eps)
        fd2 = (pp - 2.0 * p0 + pm) / (eps * eps)
        assert abs(dp0 - fd1) < 1e-8 and abs(d2p0 - fd2) < 1e-5
        # Also verify closed-form beta=0 formula: d2phi(0) = sum x_i x_j (D_ij - r_i - c_j + Dbar)^2
        S_z, _, _, _, _ = sinkhorn_newton(D, 0.0, pi)
        _, dp_z, d2p_z, _, _ = phi_and_ode_derivs(D, S_z, pi)
        Df = D.astype(float)
        r_vec = Df @ pi
        c_vec = pi @ Df
        dbar = float(pi @ r_vec)
        res0 = Df - r_vec[:, None] - c_vec[None, :] + dbar
        d2_closed = float(np.sum(np.outer(pi, pi) * res0 * res0))
        assert abs(-dp_z - dbar) < 1e-14 and abs(d2p_z - d2_closed) < 1e-13
        print(f"  [PASS] ODE & beta=0 variance check ({lbl:<8}): |dPhi-fd|={abs(dp0-fd1):.2e}, |d2Phi-fd|={abs(d2p0-fd2):.2e}, |d2(0)-closed|={abs(d2p_z-d2_closed):.2e}")

    # 2. Full beta-profile anatomy table
    suite = [
        ("C5^{1,2} (q=2,reg)", circulant(5, [1, 2]), 2),
        ("C7^{1,2} (q=3,reg)", circulant(7, [1, 2]), 3),
        ("C9^{1,2} (q=4,reg)", circulant(9, [1, 2]), 4),
        ("C11^{1,2} (q=5,reg)", circulant(11, [1, 2]), 5),
        ("C11^{1,2,4} (q=3,reg)", circulant(11, [1, 2, 4]), 3),
        ("C15^{1,2,4,8} (q=3,reg)", circulant(15, [1, 2, 4, 8]), 3),
        ("W_4^{(3)} (q=3,reg)", build_Wd_L(4, 3), 3),
        ("W_5^{(3)} (q=4,reg)", build_Wd_L(5, 3), 4),
        ("C5+clone (q=2,outreg)", build_clone_non_eulerian(5, [1, 2]), 2),
        ("C7+clone (q=3,outreg)", build_clone_non_eulerian(7, [1, 2]), 3),
        ("C9+clone (q=4,outreg)", build_clone_non_eulerian(9, [1, 2]), 4),
        ("T4 (q=2,irreg)", T4, 2),
        ("T8_diam2 (q=2,irreg)", T8, 2),
        ("TT8+G4 (q=2,irreg)", build_tt_fb(4), 2),
        ("D21(1,4) (q=3,irreg)", build_d21(1, 4), 3),
        ("EulD21(2,11) (q=5,eul)", blowup_unweighted(build_d21(2, 11), [1, 2, 1] * 11), 5),
        ("EulD21(2,13) (q=6,eul)", blowup_unweighted(build_d21(2, 13), [1, 2, 1] * 13), 6),
        ("prime_2 (q=3,irreg)", PRIME2, 3),
    ]
    print(f"\n  {'Graph':<24} {'q':>1} {'d':>2} {'D(0)':>8} {'-D\'(0)':>9} {'D\'\'(0)':>9} {'min(-D\')':>10} {'at_b':>5} {'min_D':>9}")
    print("  " + "-" * 86)
    betas = (0.0, 0.05, 0.2, 0.4, 0.7, 1.0, 1.5, 2.5, 5.0)
    for name, A, q in suite:
        d = int(np.min(A.sum(axis=1)))
        D = shortest_path_matrix(A)
        pi = stationary_pi(A)
        S0, _, _, _, _ = sinkhorn_newton(D, 0.0, pi)
        p0, dp0, d2p0, _, _ = phi_and_ode_derivs(D, S0, pi)
        b0, db0, d2b0 = B_qd_derivs(q, d, 0.0)
        if q == 2:
            # Verify unconditional q=2 beta=0 rate floor: -Phi'(0) >= 3d/(2d+1) = -B'_{2,d}(0)
            assert (-dp0) >= (-db0) - 1e-13
        min_rd = 1e9
        min_b = -1.0
        min_D = 1e9
        for b in betas:
            Sb, _, _, _, _ = sinkhorn_newton(D, b, pi)
            pb, dpb, _, _, _ = phi_and_ode_derivs(D, Sb, pi)
            bb, dbb, _ = B_qd_derivs(q, d, b)
            rd = (-dpb) - (-dbb)
            if rd < min_rd:
                min_rd = rd
                min_b = b
            min_D = min(min_D, pb - bb)
        print(f"  {name:<24} {q:>1} {d:>2} {p0-b0:+8.5f} {(-dp0)-(-db0):+9.5f} {d2p0-d2b0:+9.5f} {min_rd:+10.6f} {min_b:5.2f} {min_D:+9.6f}")

    # 3. Verify rate dominance -Phi'(beta) >= -B'_{q,d}(beta) across 1,000+ Abelian circulants q=2..5
    checked = 0
    for q in (2, 3, 4, 5):
        for n in range(q + 1, 20):
            for d in range(2, min(5, (n - 1) // q + 1)):
                if math.comb(n - 1, d) > 250:
                    continue
                for steps in combinations(range(1, n), d):
                    if any((n - s) in steps for s in steps):
                        continue
                    A = circulant(n, steps)
                    if not is_qfree(A, q):
                        continue
                    D = shortest_path_matrix(A)
                    if np.any(D < 0):
                        continue
                    checked += 1
                    row0 = D[0].astype(float)
                    for b in (0.1, 0.5, 1.5, 3.0):
                        ew = np.exp(-b * row0)
                        r_phi = float(np.sum(row0 * ew)) / float(np.sum(ew))
                        _, db, _ = B_qd_derivs(q, d, b)
                        assert r_phi >= (-db) - 1e-12
    print(f"  [PASS] Regular Abelian circulant rate dominance -Phi'(beta) >= -B'_{'{q,d}'}(beta): {checked}/{checked} (0 viols).")


# =============================================================================
# Suite 2: Theorem T2 — Exact O(u^3) Dirichlet-Energy Law & O(u^4) Renyi-2 Collapse
# =============================================================================

def verify_suite2_u3_dirichlet_and_renyi2():
    print("\n" + "=" * 98)
    print("SUITE 2 (THM T2): EXACT O(u^3) DIRICHLET-ENERGY CURVATURE LAW & O(u^4) RENYI-2 COLLAPSE")
    print("=" * 98)

    cases = [
        ("C5+clone (q=2,d=2)", build_clone_non_eulerian(5, [1, 2]), 2),
        ("C7+clone (q=3,d=2)", build_clone_non_eulerian(7, [1, 2]), 3),
        ("C9+clone (q=4,d=2)", build_clone_non_eulerian(9, [1, 2]), 4),
        ("W_4^{(3)} (q=3,d=4)", build_Wd_L(4, 3), 3),
        ("W_5^{(3)} (q=4,d=5)", build_Wd_L(5, 3), 4),
        ("C15^{1,2,4,8} (q=3)", circulant(15, [1, 2, 4, 8]), 3),
    ]
    for name, A, q in cases:
        n = A.shape[0]
        d = int(A[0].sum())
        assert np.all(A.sum(axis=1) == d)
        D = shortest_path_matrix(A)
        pi = stationary_pi(A)
        P = A.astype(float) / d
        Pstar = (pi[None, :] * P.T) / pi[:, None]
        Lrev = np.eye(n) - 0.5 * (P + Pstar)
        A2 = (D == 2).astype(float)
        A3 = (D == 3).astype(float)
        n2_plus = A2.sum(axis=1)
        nu2_minus = (pi @ A2) / pi
        n3_plus = A3.sum(axis=1)
        rhs = nu2_minus - n2_plus
        M = np.vstack([2.0 * d * Lrev, pi[None, :]])
        eta, _, _, _ = np.linalg.lstsq(M, np.concatenate([rhs, [0.0]]), rcond=None)
        assert float(np.max(np.abs(2.0 * d * (Lrev @ eta) - rhs))) < 1e-11
        dir_energy = d * float(pi @ (eta * (Lrev @ eta)))
        E_n2 = float(pi @ n2_plus)
        E_n3 = float(pi @ n3_plus)
        c1_pred = float(d)
        c2_pred = E_n2 - 0.5 * d * d
        c3_pred = (d ** 3) / 3.0 - d * E_n2 + E_n3 - dir_energy

        b = 9.0
        u = math.exp(-b)
        S, _, _, _, _ = sinkhorn_newton(D, b, pi, tol=1e-15)
        phi = -float(np.sum(pi * np.log(np.diag(S) / pi)))
        phi2 = -math.log(float(np.trace(S)))
        c3_emp = (phi - c1_pred * u - c2_pred * u * u) / (u ** 3)
        assert abs(c3_emp - c3_pred) < 1e-2

        # Verify exact O(u^4) Renyi-2 Jensen gap at b4 = 5.5 (u^4 ~ 2.8e-10, cleanly above float64 eps):
        # Phi_Sink - Phi_2 = 0.5 * Var_pi(sigma_2) * u^4 + O(u^5)
        b4 = 5.5
        u4 = math.exp(-b4)
        S4, _, _, _, _ = sinkhorn_newton(D, b4, pi, tol=1e-15)
        phi_4 = -float(np.sum(pi * np.log(np.diag(S4) / pi)))
        phi2_4 = -math.log(float(np.trace(S4)))
        sigma2 = d * d - n2_plus - d * (eta - P @ eta)
        var_s2 = float(pi @ ((sigma2 - float(pi @ sigma2)) ** 2))
        gap_emp = (phi_4 - phi2_4) / (u4 ** 4)
        if var_s2 > 1e-8:
            assert abs(gap_emp - 0.5 * var_s2) / (0.5 * var_s2) < 6e-2
        else:
            assert abs(gap_emp) < 1e-3
        print(f"  [PASS] {name:<22}: DirE={dir_energy:.6f}, c3_pred={c3_pred:+9.5f} vs emp={c3_emp:+9.5f} | u^4 Renyi-2 gap pred={0.5*var_s2:.5f} vs emp={gap_emp:.5f}")


# =============================================================================
# Suite 3: Theorem T3 — Minimax Capacity, PF Identity, Girth-Irreversibility, & M_ij
# =============================================================================

def verify_suite3_minimax_pf_girth_kl():
    print("\n" + "=" * 98)
    print("SUITE 3 (THM T3): GURVITS-SINKHORN CAPACITY, PF MAX-MARGINAL, GIRTH-IRREVERSIBILITY & M_ij")
    print("=" * 98)

    cases = [
        ("C5^{1,2} (tight q=2)", circulant(5, [1, 2]), 2, True),
        ("C7^{1,2} (tight q=3)", circulant(7, [1, 2]), 3, True),
        ("C9^{1,2} (tight q=4)", circulant(9, [1, 2]), 4, True),
        ("C7+clone (q=3,outreg)", build_clone_non_eulerian(7, [1, 2]), 3, False),
        ("D21(1,4) (q=3,irreg)", build_d21(1, 4), 3, False),
        ("TT8+G4 (q=2,irreg)", build_tt_fb(4), 2, False),
    ]
    for name, A, q, is_tight in cases:
        n = A.shape[0]
        D = shortest_path_matrix(A)
        pi = stationary_pi(A)
        b = 0.85
        S, p_vec, r_vec, _, _ = sinkhorn_newton(D, b, pi, tol=1e-14)
        phi_pi = -float(np.sum(pi * np.log(np.diag(S) / pi)))
        # 1. Verify Gurvits-Sinkhorn scaling minimax formula on true (p, r) and a perturbed (p', r')
        K = np.exp(-b * D.astype(float))
        num = float(np.sum((p_vec[:, None] * p_vec[None, :] * (r_vec[:, None] / r_vec[None, :])) * K))
        den = math.exp(float(np.sum(pi * np.log((p_vec * p_vec) / pi))))
        assert abs(math.log(num / den) - phi_pi) < 1e-12
        # Perturb (p, r) -> strictly >= phi_pi
        p_pert = p_vec * np.exp(0.15 * np.linspace(-1.0, 1.0, n))
        r_pert = r_vec * np.exp(-0.12 * np.linspace(-1.0, 1.0, n))
        num_p = float(np.sum((p_pert[:, None] * p_pert[None, :] * (r_pert[:, None] / r_pert[None, :])) * K))
        den_p = math.exp(float(np.sum(pi * np.log((p_pert * p_pert) / pi))))
        assert math.log(num_p / den_p) >= phi_pi - 1e-12

        # 2. Verify Max-Marginal Perron-Frobenius Theorem & exact KL defect
        phi_pf, _, x_pf, S_pf, _, r_pf, lam = pf_eigensystem(D, b)
        S_chk, _, _, _, _ = sinkhorn_newton(D, b, x_pf, tol=1e-14)
        assert float(np.max(np.abs(S_chk - S_pf))) < 1e-11
        P_b = S / pi[:, None]
        Q_pf = (K * r_pf[None, :]) / (lam * r_pf[:, None])
        kl_def = float(np.sum(pi[:, None] * P_b * np.log(P_b / Q_pf)))
        assert abs((phi_pf - phi_pi) - kl_def) < 1e-12 and kl_def >= -1e-14

        # 3. Verify Exact Girth-Irreversibility Conservation Law:
        #    2*b*(-Phi') + D_KL(S || S^T) = b * sum_{i!=j} S_ij (D_ij + D_ji) >= (q+1)*b*(1 - tr(S))
        Df = D.astype(float)
        kl_rev = float(np.sum(S * np.log(S / S.T)))
        lhs = 2.0 * b * float(np.sum(S * Df)) + kl_rev
        mid = b * float(np.sum(S * (Df + Df.T)))
        rhs = (q + 1) * b * (1.0 - float(np.trace(S)))
        assert abs(lhs - mid) < 1e-13 and mid >= rhs - 1e-13
        if is_tight:
            assert abs(mid - rhs) < 1e-13

        # 4. Verify Symmetrized-Girth Kernel M_ij = sqrt(S_ij S_ji) bounds
        M_sym = np.sqrt(S * S.T)
        gamma = math.exp(-0.5 * (q + 1) * b)
        trS = float(np.trace(S))
        p_norm1 = float(np.sum(p_vec))
        bc_ub = (1.0 - gamma) * trS + gamma * (p_norm1 ** 2)
        trS2_ub = (1.0 - gamma * gamma) * float(np.sum(np.diag(S) ** 2)) + (gamma * gamma) * (trS ** 2)
        assert float(np.sum(M_sym)) <= bc_ub + 1e-13
        assert float(np.sum(M_sym * M_sym)) <= trS2_ub + 1e-13
        print(f"  [PASS] {name:<22}: |PF-pi-KL|={abs((phi_pf-phi_pi)-kl_def):.1e}, girth_KL_slack={mid-rhs:+.5f}, BC_slack={bc_ub-float(np.sum(M_sym)):+.5f}")

    # 5. Verify Exact Metric-Only Obstruction: D_ij = M (i != j) satisfies girth & triangle ineq, yet Phi_Sink -> 0!
    n_obs = 7
    D_obs = 50 * (np.ones((n_obs, n_obs), dtype=np.int32) - np.eye(n_obs, dtype=np.int32))
    pi_u = np.ones(n_obs) / n_obs
    S_obs, _, _, _, _ = sinkhorn_newton(D_obs, 0.5, pi_u)
    phi_obs = -float(np.sum(pi_u * np.log(np.diag(S_obs) / pi_u)))
    assert phi_obs < 1e-9
    print(f"  [PASS] Metric-only obstruction (D_ij=50 for i!=j, b=0.5): Phi_Sink = {phi_obs:.2e} -> 0 (arc existence load-bearing).")

    # 6. Verify PF thermodynamic integral int_0^inf <S^PF(b), D> db = log n on C7+clone!
    A_cl = build_clone_non_eulerian(7, [1, 2])
    D_cl = shortest_path_matrix(A_cl)
    n_cl = A_cl.shape[0]
    val_pf, _ = quad(lambda bb: pf_eigensystem(D_cl, bb)[1], 0.0, 20.0, epsabs=1e-8, epsrel=1e-8, limit=80)
    val_pf += 2.0 * math.exp(-20.0)
    assert abs(val_pf - math.log(n_cl)) < 1e-6
    print(f"  [PASS] PF thermodynamic integral on C7+clone (n=8): int <S^PF, D> db = {val_pf:.8f} vs log(8) = {math.log(n_cl):.8f}.")


# =============================================================================
# Suite 4: Theorem T4 — Stationary In-Degree Law, All-Diameter LB, & Bilateral Half-Girth
# =============================================================================

def verify_suite4_dual_diameter_and_bilateral():
    print("\n" + "=" * 98)
    print("SUITE 4 (THM T4): IN-DEGREE GEOMETRIC-MEAN, DUAL-POTENTIAL ALL-DIAMETER & BILATERAL HALF-GIRTH")
    print("=" * 98)

    # 1. Irregular TT-free QFree(4) WITH genuine 3-step shortcuts (blowup of C_13^{1,3})!
    C13_13 = circulant(13, [1, 3])
    assert is_qfree(C13_13, 4) and is_tt_free(C13_13)
    assert np.any(((C13_13.astype(int) @ C13_13.astype(int) @ C13_13.astype(int)) > 0) & (C13_13 > 0))
    A_tt4 = blowup_unweighted(C13_13, [2, 3, 2, 4, 2, 3, 2, 5, 2, 3, 2, 4, 3])
    assert is_qfree(A_tt4, 4) and is_tt_free(A_tt4) and is_strongly_connected(A_tt4)

    # 2. Irregular TT-free QFree(3) with 3-step shortcuts (blowup of C_10^{1,3}?) -> check C_8^{1,3} is QFree(3) and TT-free!
    # Check C_11^{1,3}: 1+1=2, 1+3=4, 3+3=6 (TT-free!), 1+1+1=3 (3-step shortcut!), 3+3+5=11 -> QFree(3) (no 3-cycle: 1,1,1=3; 1,1,3=5; 1,3,3=7; 3,3,3=9)!
    C11_13 = circulant(11, [1, 3])
    assert is_qfree(C11_13, 3) and is_tt_free(C11_13)
    assert np.any(((C11_13.astype(int) @ C11_13.astype(int) @ C11_13.astype(int)) > 0) & (C11_13 > 0))
    A_tt3 = blowup_unweighted(C11_13, [2, 4, 2, 3, 2, 5, 2, 3, 2, 4, 3])
    assert is_qfree(A_tt3, 3) and is_tt_free(A_tt3) and is_strongly_connected(A_tt3)

    # 3. Diameter-3 C3-arc-covered oriented graph: irregular blowup of T8_diam2!
    T8 = np.zeros((8, 8), dtype=np.int8)
    T8[:7, :7] = circulant(7, [1, 2, 3])
    for u in (0, 2, 4, 6):
        T8[u, 7] = 1
    for v in (1, 3, 5):
        T8[7, v] = 1
    A_c3cov = blowup_unweighted(T8, [2, 1, 3, 1, 2, 2, 1, 3])
    D_c3cov = shortest_path_matrix(A_c3cov)
    assert int(np.max(D_c3cov)) == 3  # Genuine diameter 3!
    # Every arc lies on a directed 3-cycle!
    assert np.all(D_c3cov.T[A_c3cov == 1] == 2)

    tests = [
        ("Irreg TT-free QF4 (3-SC)", A_tt4, 4, True),
        ("Irreg TT-free QF3 (3-SC)", A_tt3, 3, True),
        ("Diam-3 C3-cov blowup T8", A_c3cov, 2, False),
        ("TT8+G4 (q=2, irreg)", build_tt_fb(4), 2, False),
        ("D21(1,4) (q=3, irreg)", build_d21(1, 4), 3, False),
        ("C7+clone (q=3, outreg)", build_clone_non_eulerian(7, [1, 2]), 3, False),
    ]
    for name, A, q, is_tt in tests:
        D = shortest_path_matrix(A)
        diam = int(np.max(D))
        pi = stationary_pi(A)
        dg_out = math.exp(float(pi @ np.log(A.sum(axis=1))))
        dg_in = math.exp(float(pi @ np.log(A.sum(axis=0))))
        H_pi = -float(np.sum(pi * np.log(pi)))
        # Universal stationary in-degree geometric-mean law:
        assert dg_in >= dg_out - 1e-12
        # Universal q=2 sharper bound H(pi) >= log(2*d_geom + 1):
        assert H_pi >= math.log(2.0 * dg_out + 1.0) - 1e-12
        # Bilateral half-girth closure on TT-free QFree(3) and QFree(4):
        if is_tt:
            assert H_pi >= math.log(q * dg_out + 1.0) - 1e-12
        # Dual-potential all-diameter lower bound & reverse-arc girth lower bound for all beta:
        P = A.astype(float) / A.sum(axis=1, keepdims=True)
        gamma_bar = float(np.sum((pi[:, None] * P) * D.T))
        for b in (0.0, 0.3, 1.0, 2.5):
            S, _, _, _, _ = sinkhorn_newton(D, b, pi)
            phi = -float(np.sum(pi * np.log(np.diag(S) / pi)))
            lb_diam = math.log((1.0 - math.exp(-diam * b)) + dg_out * (math.exp(-b) - math.exp(-diam * b)) + math.exp(H_pi - diam * b))
            lb_rev = math.log(1.0 + dg_out * (math.exp(-b) + math.exp(-gamma_bar * b)))
            assert phi >= lb_diam - 1e-11 and phi >= lb_rev - 1e-11
            if name.startswith("Diam-3 C3-cov"):
                assert abs(gamma_bar - 2.0) < 1e-13
                assert phi >= B_qd_derivs(2, dg_out, b)[0] - 1e-11
        print(f"  [PASS] {name:<25} (diam={diam}, gbar={gamma_bar:.2f}): d_in_g={dg_in:.4f}>=d_out_g={dg_out:.4f}, H(pi)={H_pi:.4f}>=log({q}*dg+1)={math.log(q*dg_out+1):.4f}")


# =============================================================================
# Suite 5: Theorem T5 — Stationary SNC (T4 Exact Kill, 4 Closures, & Ruthless SA)
# =============================================================================

def verify_suite5_stationary_snc():
    print("\n" + "=" * 98)
    print("SUITE 5 (THM T5): STATIONARY SNC — EXACT Q KILL ON T4, CAUCHY-SCHWARZ CLOSURE & SA STRESS")
    print("=" * 98)

    # 1. Exact Fraction disproof of irregular E_pi[|N_2^+| - d^+] >= 0 on 4-vertex tournament T4
    T4 = [[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1], [1, 1, 0, 0]]
    pi_T4 = exact_stationary_pi_fraction(T4)
    assert pi_T4 == [Fraction(3, 13), Fraction(4, 13), Fraction(4, 13), Fraction(2, 13)]
    A_T4 = np.array(T4, dtype=np.int8)
    d_T4 = [int(x) for x in A_T4.sum(axis=1)]
    n2_T4 = [int(x) for x in n2_counts(A_T4)]
    assert d_T4 == [1, 1, 2, 2] and n2_T4 == [1, 2, 1, 1]
    exact_diff = sum(pi_T4[i] * (n2_T4[i] - d_T4[i]) for i in range(4))
    assert exact_diff == Fraction(-2, 13) < 0
    print(f"  [KILLED B6] Exact Q witness T4 (4v SC tournament): pi={[str(x) for x in pi_T4]}, E_pi[|N2+|-d+] = {exact_diff} < 0!")

    # 2. Verify 3-line Cauchy-Schwarz theorem on equalizable oriented graphs & tournaments:
    #    (pi^T s + 2)^2 <= (1 - pi^T G pi)(S^2 - s^T G s) => S - 2 - pi^T s >= 0!
    rng = np.random.default_rng(20261229)
    eq_checked = 0
    min_cs_slack = 1e9
    for k in (5, 6, 7, 8, 9):
        for trial in range(600):
            H = np.zeros((k, k), dtype=np.int8)
            if trial < 400:
                # Perturbed near-regular tournament (frequently equalizable!)
                for i in range(k):
                    for step_d in range(1, (k + 1) // 2):
                        H[i, (i + step_d) % k] = 1
                    if k % 2 == 0 and i < k // 2:
                        H[i, i + k // 2] = 1
                for _ in range(int(rng.integers(1, min(4, k)))):
                    u = int(rng.integers(0, k))
                    v = int(rng.integers(0, k))
                    if u != v:
                        if rng.random() < 0.85:
                            H[u, v], H[v, u] = H[v, u], H[u, v]
                        else:
                            H[u, v] = H[v, u] = 0
            else:
                p_edge = 1.0 if rng.random() < 0.5 else rng.uniform(0.65, 0.95)
                for i in range(k):
                    for j in range(i + 1, k):
                        if rng.random() < p_edge:
                            if rng.random() < 0.5:
                                H[i, j] = 1
                            else:
                                H[j, i] = 1
            if not is_strongly_connected(H):
                continue
            Hf = H.astype(float)
            s = None
            try:
                s0 = np.linalg.solve(Hf, np.ones(k))
                if np.all(s0 > 1e-8) and float(np.max(np.abs(Hf @ s0 - 1.0))) < 1e-8:
                    s = s0
            except np.linalg.LinAlgError:
                pass
            if s is None:
                c = np.zeros(k + 1)
                c[-1] = -1.0
                A_ub = np.zeros((k, k + 1))
                for i in range(k):
                    A_ub[i, i] = -1.0
                    A_ub[i, k] = 1.0
                res = linprog(c, A_ub=A_ub, b_ub=np.zeros(k), A_eq=np.hstack([Hf, np.zeros((k, 1))]),
                              b_eq=np.ones(k), bounds=[(0.0, None)] * (k + 1), method="highs")
                if res.success and res.x[-1] > 1e-6:
                    s = res.x[:k]
            if s is None:
                continue
            P = Hf * s[None, :]
            M = P.T - np.eye(k)
            M[-1, :] = 1.0
            pi = np.linalg.solve(M, np.eye(k)[-1])
            pi /= np.sum(pi)
            G = np.ones((k, k)) - np.eye(k) - Hf - Hf.T
            S_tot = float(np.sum(s))
            lhs = (float(pi @ s) + 2.0) ** 2
            rhs = (1.0 - float(pi @ (G @ pi))) * (S_tot ** 2 - float(s @ (G @ s)))
            assert lhs <= rhs + 1e-10
            H2 = (((H.astype(int) @ H.astype(int)) > 0) & (H == 0) & (~np.eye(k, dtype=bool))).astype(float)
            assert float(pi @ (H2 @ s)) >= 1.0 - 1e-10
            min_cs_slack = min(min_cs_slack, rhs - lhs)
            eq_checked += 1
    assert eq_checked >= 150
    print(f"  [PASS] 3-line Cauchy-Schwarz equalizer-blowup theorem: {eq_checked}/{eq_checked} equalizable oriented graphs & tournaments, min CS slack={min_cs_slack:+.2e} >= 0.")

    # 3. Verify cyclic-block AM-GM closure on explicit d-out-regular C_L[C_{s_i}^{1..a_i}] blowups!
    for L, d, a_list in [(3, 9, [1, 2, 3]), (4, 11, [0, 2, 4, 1]), (5, 13, [1, 4, 2, 5, 0])]:
        s_list = [d - a_list[(i - 1) % L] for i in range(L)]
        assert all(s_list[i] >= 2 * a_list[i] + 1 for i in range(L))
        blocks = [circulant(s_list[i], range(1, a_list[i] + 1)) for i in range(L)]
        A_cyc = lex_sub(circulant(L, [1]), blocks)
        assert np.all(A_cyc.sum(axis=1) == d) and is_qfree(A_cyc, 2) and is_strongly_connected(A_cyc)
        pi_c = stationary_pi(A_cyc)
        exc_emp = float(pi_c @ n2_counts(A_cyc)) - d
        # Exact AM-GM formula: sum (a_i - a_{i+1})/(d - a_i) / sum 1/(d - a_i)
        Z_inv = sum(1.0 / (d - a_list[i]) for i in range(L))
        exc_pred = sum((a_list[i] - a_list[(i + 1) % L]) / (d - a_list[i]) for i in range(L)) / Z_inv
        assert abs(exc_emp - exc_pred) < 1e-12 and exc_pred >= -1e-14
    print("  [PASS] Cyclic-block AM-GM Stationary SNC identity verified to 1e-12 across L=3,4,5.")

    # 4. Ruthless SA on d-out-regular QFree(2) Stationary SNC across n = 7..22
    total_sa = 0
    global_min_snc = 1e9
    for n, d in [(7, 2), (8, 2), (9, 3), (10, 3), (12, 4), (15, 5), (18, 6), (22, 7)]:
        A = circulant(n, list(range(1, d + 1)))
        cur = float(stationary_pi(A) @ n2_counts(A)) - d
        best = cur
        for step in range(450):
            u = int(rng.integers(0, n))
            outs = np.flatnonzero(A[u])
            v_old = int(outs[rng.integers(0, d)])
            cands = [w for w in range(n) if w != u and A[u, w] == 0 and A[w, u] == 0]
            if not cands:
                continue
            v_new = int(cands[rng.integers(0, len(cands))])
            A[u, v_old] = 0
            A[u, v_new] = 1
            if not is_strongly_connected(A):
                A[u, v_new] = 0
                A[u, v_old] = 1
                continue
            total_sa += 1
            val = float(stationary_pi(A) @ n2_counts(A)) - d
            assert val >= -1e-10, f"Stationary SNC violation at n={n}, d={d}: {val}"
            T = max(0.002, 0.15 * (1.0 - step / 450.0))
            if val < cur or rng.random() < math.exp((cur - val) / T):
                cur = val
                best = min(best, val)
            else:
                A[u, v_new] = 0
                A[u, v_old] = 1
        global_min_snc = min(global_min_snc, best)
    print(f"  [PASS] Deterministic d-out-regular QFree(2) SA ({total_sa} valid moves, n=7..22): min(E_pi[|N2+|]-d) = {global_min_snc:+.6f} >= 0 (0 viols).")


# =============================================================================
# Suite 6: Theorem T6 — Exact Kills of Wave 11 Conj B6 (q >= 4) & Renyi-2 (q >= 3)
# =============================================================================

def verify_suite6_kills_b4_to_b8():
    print("\n" + "=" * 98)
    print("SUITE 6 (THM T6): EXACT DISPROOFS OF CONJ B6 (ALL q>=4), RENYI-2 (ALL q>=3), B_{q,dg} & RATE")
    print("=" * 98)

    # 1. Exact Q witness for Kill B7 (Renyi-2 H2(pi) < log(3d+1) at q=3): C_4[Greedy-Cap-TT_6] (24v, 6-out-reg QF3)
    W3 = build_greedy_cap_tt_block(1, 6).tolist()
    p3_exact = exact_stationary_pi_fraction(W3)
    # Full 24v graph has 4 identical blocks: ||pi||_2^2 = (1/4) * sum(p_i^2)
    norm2_q3 = Fraction(1, 4) * sum(v * v for v in p3_exact)
    assert norm2_q3 > Fraction(1, 19)  # 3*6 + 1 = 19!
    A_q3_h2 = build_full_greedy_cap_tt(3, 1, 6)
    assert A_q3_h2.shape[0] == 24 and np.all(A_q3_h2.sum(axis=1) == 6) and is_qfree(A_q3_h2, 3) and is_strongly_connected(A_q3_h2)
    print(f"  [KILLED B7 — EXACT Q] q=3 Renyi-2: C_4[Greedy-Cap-TT_6] (24v, 6-outreg QF3): ||pi||_2^2 = {norm2_q3} > 1/19 (gap={-math.log(float(norm2_q3))-math.log(19):+.7f} < 0)!")

    # 2. Exact Q witnesses for Kill B8 at beta=0 (H(pi) < log(qd+1)) for q = 5, 6, 7!
    for q, m in [(5, 8), (6, 4), (7, 3)]:
        W = build_greedy_cap_tt_block(1, m).tolist()
        p_ex = exact_stationary_pi_fraction(W)
        A = build_full_greedy_cap_tt(q, 1, m)
        L = q + 1
        N = L * m
        assert A.shape[0] == N and np.all(A.sum(axis=1) == m) and is_qfree(A, q) and is_strongly_connected(A)
        h1 = math.log(L) - sum(float(v) * math.log(float(v)) for v in p_ex)
        tgt = math.log(q * m + 1)
        assert h1 < tgt - 1e-4
        print(f"  [KILLED B8 — beta=0 EXACT Q pi] q={q}: C_{L}[Greedy-Cap-TT_{m}] ({N:2d}v, {m}-outreg QF{q}): H(pi)-log({q*m+1}) = {h1-tgt:+.7f} < 0!")

    # 3. Full unlumped Sinkhorn verification of Kill B8 at q = 4 (70v, b=0.50) and q = 5 (36v, b=0.25)
    for q, m, b_kill in [(4, 14, 0.50), (5, 6, 0.25)]:
        A = build_full_greedy_cap_tt(q, 1, m)
        N = A.shape[0]
        assert np.all(A.sum(axis=1) == m) and is_qfree(A, q) and is_strongly_connected(A)
        D = shortest_path_matrix(A)
        pi = stationary_pi(A)
        S, _, _, _, _ = sinkhorn_newton(D, b_kill, pi, tol=1e-13)
        assert float(np.max(np.abs(S.sum(axis=1) - pi))) < 1e-12
        assert float(np.max(np.abs(S.sum(axis=0) - pi))) < 1e-12
        phi_pi = -float(np.sum(pi * np.log(np.diag(S) / pi)))
        B_val = B_qd_derivs(q, m, b_kill)[0]
        assert phi_pi - B_val < -5e-4
        print(f"  [KILLED B8 — FULL {N}x{N} SINKHORN] q={q}, d={m:2d}, b={b_kill:.2f}: Phi_Sink(D,pi;b) - B_{{{q},{m}}} = {phi_pi-B_val:+.7f} < 0!")

    # 4. Exact continuum -1/288 k^2 asymptotics & finite O(m) beta=0 witness at q = 4 (k=5, m=1500, n=31500)
    def greedy_cap_continuum_gap4(k):
        eps = 1.0 / k
        a = eps / (1.0 + eps)
        I1 = (1.0 / eps) * math.exp(eps) * (a - 1.0 + math.exp(-a))
        I2 = (1.0 / eps) * (math.exp(eps) - math.exp(eps * a))
        C = 1.0 / (I1 + I2)
        h1a, _ = quad(lambda y: 0.0 if y <= 0.0 else -(C / eps * math.exp(eps) * (1.0 - math.exp(-y))) * math.log(C / eps * math.exp(eps) * (1.0 - math.exp(-y))), 0.0, a, epsabs=1e-13)
        h1b, _ = quad(lambda y: -(C * math.exp(eps * y)) * math.log(C * math.exp(eps * y)), a, 1.0, epsabs=1e-13)
        return math.log(1.0 + 0.25 * eps) + h1a + h1b

    g4_k5 = greedy_cap_continuum_gap4(5)
    g4_k1000 = greedy_cap_continuum_gap4(1000)
    assert g4_k5 < -4e-5
    assert abs((1000 ** 2) * g4_k1000 - (-1.0 / 288.0)) < 2e-5
    # Verify exact finite m=1500, k=5 (n=31500, d=7500) via O(m) prefix-sum solver
    k_f, m_f = 5, 1500
    d_f = k_f * m_f
    q1, r1 = divmod(d_f, k_f + 1)
    i_top = max(i for i in range(m_f) if (k_f + 1) * (m_f - 1 - i) >= d_f)
    p_f = np.ones(m_f, dtype=float) / m_f
    for _ in range(400):
        diff = np.zeros(m_f + 1, dtype=float)
        s_top = float(np.sum(p_f[:i_top + 1])) / d_f
        diff[m_f - q1] += (k_f + 1) * s_top
        diff[m_f] -= (k_f + 1) * s_top
        if r1 > 0:
            diff[m_f - q1 - 1] += r1 * s_top
            diff[m_f - q1] -= r1 * s_top
        for i in range(i_top + 1, m_f):
            pi_d = p_f[i] / d_f
            if i + 1 < m_f:
                diff[i + 1] += (k_f + 1) * pi_d
                diff[m_f] -= (k_f + 1) * pi_d
            rem = d_f - (k_f + 1) * (m_f - 1 - i)
            q2, r2 = divmod(rem, k_f)
            if q2 > 0:
                diff[i + 1 - q2] += k_f * pi_d
                diff[i + 1] -= k_f * pi_d
            if r2 > 0:
                diff[i - q2] += r2 * pi_d
                diff[i + 1 - q2] -= r2 * pi_d
        p_new = np.cumsum(diff[:-1])
        if float(np.max(np.abs(p_new - p_f))) < 1e-14:
            p_f = p_new
            break
        p_f = p_new
    gap_q4_b0 = math.log(21) - float(np.sum(p_f * np.log(p_f))) - math.log(4 * d_f + 1)
    assert gap_q4_b0 < -5e-6
    print(f"  [KILLED B8 — q=4 beta=0] Continuum k=5: {g4_k5:+.8f}; k^2*gap(1000)={1e6*g4_k1000:+.7f} (exact -1/288={-1/288:+.7f}); finite m=1500 (n=31500): {gap_q4_b0:+.8f} < 0!")

    # 5. Verify Kills B4 (pi-weighted B_{q, d_geom}) and B5 (pi-weighted & PF rate dominance)
    A_e5 = blowup_unweighted(build_d21(2, 11), [1, 2, 1] * 11)
    D_e5 = shortest_path_matrix(A_e5)
    pi_e5 = stationary_pi(A_e5)
    dg_e5 = math.exp(float(pi_e5 @ np.log(A_e5.sum(axis=1))))
    S_e5, _, _, _, _ = sinkhorn_newton(D_e5, 0.5, pi_e5)
    phi_e5 = -float(np.sum(pi_e5 * np.log(np.diag(S_e5) / pi_e5)))
    gap_b4 = phi_e5 - B_qd_derivs(5, dg_e5, 0.5)[0]
    assert gap_b4 < -0.004

    A_e6 = blowup_unweighted(build_d21(2, 13), [1, 2, 1] * 13)
    D_e6 = shortest_path_matrix(A_e6)
    pi_e6 = stationary_pi(A_e6)
    S_e6, _, _, _, _ = sinkhorn_newton(D_e6, 0.7, pi_e6)
    rate_pi_e6 = float(np.sum(S_e6 * D_e6.astype(float)))
    _, rate_pf_e6, _, _, _, _, _ = pf_eigensystem(D_e6, 0.7)
    _, db_e6, _ = B_qd_derivs(6, 8, 0.7)
    gap_b5_pi = rate_pi_e6 - (-db_e6)
    gap_b5_pf = rate_pf_e6 - (-db_e6)
    assert gap_b5_pi < -0.006 and gap_b5_pf < -0.004
    print(f"  [KILLED B4] Eul D21(2,11) (44v, q=5, b=0.5): Phi_pi - B_{{5, d_geom}} = {gap_b4:+.6f} < 0!")
    print(f"  [KILLED B5] Eul D21(2,13) (52v, q=6, b=0.7): rate_pi - RB = {gap_b5_pi:+.6f} < 0, rate_PF - RB = {gap_b5_pf:+.6f} < 0!")


# =============================================================================
# Suite 7: Conjecture B6-PF (Max-Marginal log rho(e^{-beta D}) >= B_{q,d}) Repair Audit
# =============================================================================

def verify_suite7_pf_repair_audit():
    print("\n" + "=" * 98)
    print("SUITE 7 (CONJ B6-PF REPAIR): MAX-MARGINAL log rho(e^{-beta D}) >= B_{q,d}(beta) AUDIT")
    print("=" * 98)

    killers = [
        ("Greedy-Cap(4,1,14) [B8]", build_full_greedy_cap_tt(4, 1, 14), 4),
        ("Greedy-Cap(5,1,8) [B8]", build_full_greedy_cap_tt(5, 1, 8), 5),
        ("Greedy-Cap(6,1,4) [B8]", build_full_greedy_cap_tt(6, 1, 4), 6),
        ("Greedy-Cap(7,1,3) [B8]", build_full_greedy_cap_tt(7, 1, 3), 7),
        ("C7+clone_8v [Kill B1]", build_clone_non_eulerian(7, [1, 2]), 3),
        ("Eul D21(2,13) [B2/B5]", blowup_unweighted(build_d21(2, 13), [1, 2, 1] * 13), 6),
        ("Eul D21(2,11) [B3/B4]", blowup_unweighted(build_d21(2, 11), [1, 2, 1] * 11), 5),
        ("W_4^{(3)} [W34/W43]", build_Wd_L(4, 3), 3),
        ("TT8+G4 [q=2 irreg]", build_tt_fb(4), 2),
        ("D21(1,4) [D21]", build_d21(1, 4), 3),
    ]
    for name, A, q in killers:
        d = int(np.min(A.sum(axis=1)))
        D = shortest_path_matrix(A)
        min_gap = 1e9
        for b in (0.0, 0.2, 0.5, 1.0, 2.0, 4.0):
            phi_pf = pf_eigensystem(D, b)[0]
            min_gap = min(min_gap, phi_pf - B_qd_derivs(q, d, b)[0])
        assert min_gap >= -1e-11
        print(f"  [PASS PF] {name:<25} (n={A.shape[0]:2d}, q={q}, d={d:2d}): min_b(log rho - B_{{q,d}}) = {min_gap:+.6f} >= 0")

    # Deterministic SA trying to violate Conj B6-PF across q = 2, 3, 4, 5
    rng = np.random.default_rng(20261230)
    total_evals = 0
    for q, n, d in [(2, 9, 3), (3, 11, 3), (4, 14, 3), (5, 16, 2)]:
        A = circulant(n, list(range(1, d + 1)))
        assert is_qfree(A, q)
        D = shortest_path_matrix(A)
        cur = min(pf_eigensystem(D, b)[0] - B_qd_derivs(q, d, b)[0] for b in (0.2, 0.8, 2.0))
        best = cur
        for _ in range(220):
            u = int(rng.integers(0, n))
            outs = np.flatnonzero(A[u])
            A_try = A.copy()
            if len(outs) > d and rng.random() < 0.4:
                A_try[u, int(outs[rng.integers(0, len(outs))])] = 0
            else:
                v_old = int(outs[rng.integers(0, len(outs))])
                cands = [w for w in range(n) if w != u and A_try[u, w] == 0 and A_try[w, u] == 0]
                if not cands:
                    continue
                A_try[u, v_old] = 0
                A_try[u, int(cands[rng.integers(0, len(cands))])] = 1
            if not is_qfree(A_try, q):
                continue
            D_try = shortest_path_matrix(A_try)
            if np.any(D_try < 0):
                continue
            total_evals += 1
            val = min(pf_eigensystem(D_try, b)[0] - B_qd_derivs(q, d, b)[0] for b in (0.2, 0.8, 2.0))
            assert val >= -1e-10
            if val < cur + 0.005:
                A, cur = A_try, val
                best = min(best, val)
        print(f"  [PASS PF-SA] q={q}, n={n:2d}, d={d}: min(log rho - B_{{q,d}}) = {best:+.6f} >= 0")
    print(f"  [PASS] Conj B6-PF survived 10/10 killers + {total_evals} SA evaluations (0 violations).")


def main():
    t0 = time.time()
    verify_suite1_pde_and_anatomy()
    verify_suite2_u3_dirichlet_and_renyi2()
    verify_suite3_minimax_pf_girth_kl()
    verify_suite4_dual_diameter_and_bilateral()
    verify_suite5_stationary_snc()
    verify_suite6_kills_b4_to_b8()
    verify_suite7_pf_repair_audit()
    print("\n" + "=" * 98)
    print(f"ALL WAVE 12 SLOT 1B VERIFICATION CHECKS PASSED (EXIT=0, 0 WARNINGS) in {time.time() - t0:.2f}s")
    print("=" * 98)


if __name__ == "__main__":
    main()
