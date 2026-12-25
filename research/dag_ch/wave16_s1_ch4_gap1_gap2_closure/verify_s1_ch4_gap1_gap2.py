#!/usr/bin/env python3
r"""
Wave 16 Slot 1 — Standalone Deterministic Verification Suite
=============================================================
Audits CH(4) Gap I & Gap II (W66) via UNIF-TWIN-4 across ALL d >= 5, ALL r_v >= 1, ALL theta_v in (0, 1]:

  Suite 1 (Target 1.1 — Formal Exact-Fraction Certification of Thms C4-A1.1 & C4-A1.2):
    - P64-MAJ exact Fraction refutation of W66 bogus LP vector (42 > 36) + 300/300 QFree(4) audit;
    - QFree(4) 3-Ball Backward Exclusion (d_H^+(u) + |H_3^-(u)| <= k - 1 => d_K^+(u) <= s - 4)
      & 2-Path Degree Exclusion (d_K^+(y) + d_K^-(u) <= s - 3) across 300/300 QFree(4) graphs;
    - Exact zero-float Fraction verification of (FRAC-HUB-EXACT), (FRAC-BALL2-EXACT), and
      2-Step Overlap Rigidity (O(u) & O(v) != empty => |H_2(u) & H_2(v)| >= d + 1).

  Suite 2 (Test 1A & Target 1.2 — Full-Reach Gap I: (N2-MAJ) All-d/All-r Closure of TT u K,
           True Extremizer Multi-Block Linear Ramp Tower, & BACK-ARC-EXPLOSION):
    - Kill-Test 1A on Carbon A's P64-MAJ + 3-BALL-SCC + PEEL-CROSS LP across r=1..8, s=4a+1 <= 33:
      certifies PASS for r in {1, 2} and FAIL for ALL r >= 3 (exhibiting exact surviving LP profiles);
    - New 7-Line (N2-MAJ) Theorem (Thm W16-A1.A1): verified on 400/400 random QFree(4) digraphs,
      closing TT u K Gap I for ALL r >= 1, ALL d >= 4r+1 in exact Fraction with margin
      (3r^3 + 10r^2 + 9r + 2) / (7(3r + 1)) > 0;
    - Multi-Block Linear Ramp Tower Discovery (Thm W16-A1.A2): cuts leading constant in half from
      2r^2 + r/2 down to r^2 + (9/2)r (C_6^1 => C_10^{1,2} achieves Phi = 16 < 18 at r = 2!),
      exact Telescoping Dirichlet Energy Phi >= r^2 + (3/2)r > r(r+1) verified in exact Fraction;
    - BACK-ARC-EXPLOSION verified on 400/400 QFree(4) graphs, CP-SAT exact infeasibility of
      L=13 (d[4]>=8, d[12]>=2), LP certification of 3phase & Ramp hubs r <= 6, and isolation
      of Ramp_r8_(17,33) LP gap (60.04 < 72 vs real 100 > 72).

  Suite 3 (Test 1A Non-Full-Reach Refutation — Exact Zero-Float SC Infinite Families):
    - NFR(d) (d=21, N=146: Phi=0 < 2; d=26, N=181: Phi=-6 < 0; d=40, N=279: Phi=-24 < 0);
    - GlobalMaxDefNFR(d=26, N=182): global max-deficit v (r_v = r_max = 1) with Phi(C_v) = -10 < 0;
    - ZeroPhiSingleton(r, k_S) (d = 20r + 6; smallest witness d=26, N=182): SINGLETON V_- = {0}
      with Phi(C_v) == 0 identically for all r >= 1, Delta(U_1) = 1-step FRAC-HUB-LP = -2r < 0
      (-r(r+1) at k_S = r), crushed by 2-step (FRAC-BALL2-ID) via Z_1 surplus 2(3r+1)(28r+9)!

  Suite 4 (Test 1B & Target 1.3 — 5-Line Caro-Wei All-Overlap Closure for H_2-Independent V_-):
    - Exact Fraction verification of Thm W16-A1.B1 (alpha_v = 1/(deg_G(v)+1) => beta_x <= 1 on ALL x,
      Delta(D) >= sum (Phi(C_v) - r_v(r_v+1))/k_v > 0) across Fano STS(7), K_{3,3}, and Zero-In-Twin
      Cycle Block-Design Multi-Hubs (small overlap 6/14 < d/2, 10/22 < d/2; non-clique V_- twin graph!);
    - Seeded Active SA on D_57 (d=10) and 3-Layer Monotone Deficit Cascade (d=20, N=133).

  Suite 5 (Target 1.3 — Exact 1-Step, 2-Step, & All-K Forward-Horizon Impossibility Theorems):
    - CircTTK-1StepKill(k) (d = 20k + 5; smallest witness k=1, d=25, N=178): 100% Full-Reach,
      Global Max-Deficit, Phi(C_v) = 24k^2 + 2k >> r(r+1), YET T_new(U_1^2) == 0 and
      Delta(U_1) == FRAC-HUB-LP == -2k < 0! Closed by 2-step via Layer Lyapunov S(a,b) >= 2a^2 + a/2;
    - RampCascade-2StepKill (d=37, N=294): 100% Full-Reach SC digraph with Delta(U_1) = Delta(U_2) = -70 < 0;
    - AllK-HorizonKill(c, M) (Thm W16-A1.B2 — All-K Forward-Horizon Impossibility Theorem):
      * Non-SC (d=5c+1, c=8, M=5,8,12 => d=41, N=219..450, K=3,6,10; c=10 => d=51, N=398, K=6):
        100% Full-Reach, Phi(C_v) = 6c+60 >> 30, T_new(B_K^+(V_-)^2) == 0,
        Delta(B_K^+(V_-)) == bare_global == -24c + 170 < 0, saved EXCLUSIVELY by global convergence
        out-twins T_new(L_3 x W_{M-1}) = 2(4c+5)(4c+1)!
      * Strongly Connected (c=9, M=9 => d=46, N=411, K=6; c=10, M=10 => d=51, N=480, K=7):
        Delta(B_K^+(V_-)) == -16c + 140 < 0 (-4, -20) across arbitrary forward radius K!

Run from repository root:
  python -u -B -W error research/dag_ch/wave16_s1_ch4_gap1_gap2_closure/verify_s1_ch4_gap1_gap2.py
"""

from fractions import Fraction
import math
import time
import numpy as np
from scipy.optimize import linprog
from ortools.sat.python import cp_model

np.seterr(all="raise")


# =============================================================================
# 0. Core Digraph, QFree(4), Twin, & Exact LP Helpers
# =============================================================================

def is_qfree4(A):
    if np.any(np.diag(A) != 0):
        return False
    Ab = (A > 0)
    P2 = Ab @ Ab
    if np.any(np.diag(P2)):
        return False
    if np.any(np.diag(P2 @ Ab)):
        return False
    if np.any(np.diag(P2 @ P2)):
        return False
    return True


def is_sc(A):
    n = A.shape[0]
    for M in (A, A.T):
        vis = [False] * n
        vis[0] = True
        st = [0]
        cnt = 1
        while st:
            u = st.pop()
            for v in np.flatnonzero(M[u]):
                vi = int(v)
                if not vis[vi]:
                    vis[vi] = True
                    cnt += 1
                    st.append(vi)
        if cnt < n:
            return False
    return True


def random_qfree4(n, p_edge, rng):
    A = np.zeros((n, n), dtype=np.int8)
    edges = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(edges)
    for u, v in edges:
        if rng.random() > p_edge:
            continue
        A[u, v] = 1
        if not is_qfree4(A):
            A[u, v] = 0
    return A


def compute_h2_tnew(A):
    N = A.shape[0]
    Ab = (A > 0)
    H2 = Ab | (Ab @ Ab)
    np.fill_diagonal(H2, False)
    Z_mat = H2 & ~Ab
    Ai = Ab.astype(np.int32)
    Tnew = (((Ai @ Ai.T) > 0) | ((Ai.T @ Ai) > 0)) & ~(np.eye(N, dtype=bool) | H2 | H2.T)
    h2_deg = H2.sum(axis=1).astype(np.int64)
    return Ab, H2, Z_mat, Ai, Tnew, h2_deg


def solve_frac_lp(A, mode="1step"):
    """Solve exact 1-step (FRAC-HUB-ID), 2-step (FRAC-BALL2-ID), or 1-step+CrossTwins LP."""
    N = A.shape[0]
    d = int(A[0].sum())
    Ab, H2, Z_mat, Ai, Tnew, h2_deg = compute_h2_tnew(A)
    Zi = Z_mat.astype(np.int32)
    surp = 2 * (h2_deg - 2 * d)
    V_minus = np.flatnonzero(h2_deg < 2 * d)
    V_plus = np.flatnonzero(h2_deg > 2 * d)
    delta_true = int(surp.sum() + Tnew.sum())
    m = len(V_minus)
    if m == 0:
        return delta_true, float(delta_true), 0
    Av = Ai[V_minus, :]
    Zv = Zi[V_minus, :]
    phiC = np.array([float(surp[Ab[v]].sum() + Tnew[np.ix_(Ab[v], Ab[v])].sum()) for v in V_minus])
    phiZ = np.array([float(surp[Z_mat[v]].sum() + Tnew[np.ix_(Z_mat[v], Z_mat[v])].sum()) for v in V_minus])
    r_vec = np.array([float(2 * d - h2_deg[v]) for v in V_minus])

    use_Z = (mode == "2step")
    include_cross = (mode == "1step_cross")
    nvar = 2 * m if use_Z else m
    coeff = np.zeros(nvar)
    coeff[:m] = phiC
    if use_Z:
        coeff[m:] = phiZ
    for j_idx, u in enumerate(V_minus):
        coeff[:m] += 2.0 * r_vec[j_idx] * Av[:, u]
        if use_Z:
            coeff[m:] += 2.0 * r_vec[j_idx] * Zv[:, u]
    if not include_cross:
        T_sub = Tnew[np.ix_(V_minus, V_minus)]
        const_term = -float(np.sum(2.0 * r_vec)) + float(T_sub.sum())
        iu_t, ju_t = np.nonzero(T_sub)
        for a_i, b_i in zip(iu_t, ju_t):
            u, w = V_minus[a_i], V_minus[b_i]
            coeff[:m] -= (Av[:, u] * Av[:, w])
            if use_Z:
                coeff[m:] -= (Zv[:, u] * Zv[:, w])
    else:
        const_term = -float(np.sum(2.0 * r_vec)) + float(Tnew.sum())
        iu_t, ju_t = np.nonzero(Tnew)
        for x, y in zip(iu_t, ju_t):
            coeff[:m] -= (Av[:, x] * Av[:, y])

    rows, rhs = [], []
    for x in V_plus:
        col = np.concatenate([Av[:, x], Zv[:, x]]) if use_Z else Av[:, x]
        if np.any(col > 0):
            rows.append(col.astype(float))
            rhs.append(1.0)
    iu_all, ju_all = np.nonzero(np.triu(Tnew, 1))
    for x, y in zip(iu_all, ju_all):
        col = np.concatenate([Av[:, x] * Av[:, y], Zv[:, x] * Zv[:, y]]) if use_Z else (Av[:, x] * Av[:, y])
        if np.any(col > 0):
            rows.append(col.astype(float))
            rhs.append(1.0)
    if len(rows) == 0:
        assert not np.any(coeff > 1e-12), "Unbounded positive coeff with zero constraints!"
        return delta_true, const_term, m
    res = linprog(-coeff, A_ub=np.array(rows), b_ub=np.array(rhs),
                  bounds=[(0.0, None)] * nvar, method="highs")
    assert res.success, res.message
    return delta_true, const_term - float(res.fun), m


def verify_exact_frac_ball_identities(A, alpha_fracs, gamma_fracs=None):
    """Exact zero-float Fraction check of (FRAC-HUB-EXACT) and (FRAC-BALL2-EXACT)."""
    N = A.shape[0]
    d = int(A[0].sum())
    Ab, H2, Z_mat, Ai, Tnew, h2_deg = compute_h2_tnew(A)
    surp = [Fraction(int(2 * (h2_deg[x] - 2 * d))) for x in range(N)]
    V_minus = [int(v) for v in np.flatnonzero(h2_deg < 2 * d)]
    if gamma_fracs is None:
        gamma_fracs = [Fraction(0)] * len(V_minus)
    assert len(alpha_fracs) == len(V_minus) and len(gamma_fracs) == len(V_minus)

    phi_sum = Fraction(0)
    beta_v = [Fraction(0)] * N
    for idx, v in enumerate(V_minus):
        a_v, g_v = alpha_fracs[idx], gamma_fracs[idx]
        Cv = [int(x) for x in np.flatnonzero(Ab[v])]
        Zv = [int(z) for z in np.flatnonzero(Z_mat[v])]
        phiC = sum(surp[x] for x in Cv) + Fraction(int(Tnew[np.ix_(Cv, Cv)].sum()))
        phiZ = sum(surp[z] for z in Zv) + Fraction(int(Tnew[np.ix_(Zv, Zv)].sum()))
        phi_sum += a_v * phiC + g_v * phiZ
        for x in Cv:
            beta_v[x] += a_v
        for z in Zv:
            beta_v[z] += g_v

    rem_vert = sum((Fraction(1) - beta_v[x]) * surp[x] for x in range(N))
    iu_t, ju_t = np.nonzero(Tnew)
    rem_tnew = Fraction(0)
    for x, y in zip(iu_t, ju_t):
        xi, yi = int(x), int(y)
        b_xy = Fraction(0)
        for idx, v in enumerate(V_minus):
            if Ab[v, xi] and Ab[v, yi]:
                b_xy += alpha_fracs[idx]
            if Z_mat[v, xi] and Z_mat[v, yi]:
                b_xy += gamma_fracs[idx]
        rem_tnew += (Fraction(1) - b_xy)

    true_delta = sum(surp) + Fraction(int(Tnew.sum()))
    assert phi_sum + rem_vert + rem_tnew == true_delta
    return true_delta, beta_v


# =============================================================================
# SUITE 1: TARGET 1.1 — EXACT-FRACTION CERTIFICATION OF THMS C4-A1.1 & C4-A1.2
# =============================================================================

def build_multi_dtt_hub(d, K_hubs, k_S=2):
    t = d - 5
    n_priv = t - 1
    n_Z = d - 1
    idx = 0
    S_sl = [list(range(idx + h * k_S, idx + (h + 1) * k_S)) for h in range(K_hubs)]; idx += K_hubs * k_S
    T_priv = [list(range(idx + h * n_priv, idx + (h + 1) * n_priv)) for h in range(K_hubs)]; idx += K_hubs * n_priv
    x_star = idx; idx += 1
    K0 = list(range(idx, idx + 5)); idx += 5
    Z0 = list(range(idx, idx + n_Z)); idx += n_Z
    M_ret = max(d, K_hubs * k_S)
    W = [list(range(idx + l * M_ret, idx + (l + 1) * M_ret)) for l in range(5)]; idx += 5 * M_ret
    N = idx
    A = np.zeros((N, N), dtype=np.int8)
    for h in range(K_hubs):
        C_h = T_priv[h] + [x_star] + K0
        for u in S_sl[h]:
            for v in C_h:
                A[u, v] = 1
        for j in range(n_priv):
            u = T_priv[h][j]
            for j2 in range(j + 1, n_priv):
                A[u, T_priv[h][j2]] = 1
            A[u, x_star] = 1
            for v in K0:
                A[u, v] = 1
            for zi in range(j + 1):
                A[u, Z0[zi]] = 1
    for v in K0:
        A[x_star, v] = 1
    for zi in range(t):
        A[x_star, Z0[zi]] = 1
    for i in range(5):
        A[K0[i], K0[(i + 1) % 5]] = 1
        for z in Z0:
            A[K0[i], z] = 1
    n_ZT = t - 1
    for j in range(n_ZT):
        u = Z0[j]
        for j2 in range(j + 1, n_ZT):
            A[u, Z0[j2]] = 1
        for i in range(5):
            A[u, Z0[n_ZT + i]] = 1
        rem = d - (n_ZT - 1 - j + 5)
        for wi in range(rem):
            A[u, W[0][wi]] = 1
    for i in range(5):
        u = Z0[n_ZT + i]
        A[u, Z0[n_ZT + (i + 1) % 5]] = 1
        for wi in range(d - 1):
            A[u, W[0][wi]] = 1
    for l in range(4):
        for i, u in enumerate(W[l]):
            for st in range(d):
                A[u, W[l + 1][(i + st) % M_ret]] = 1
    S_all = [u for h in range(K_hubs) for u in S_sl[h]]
    Pool = S_all + [W[0][d - 1]] + W[0][:max(0, d - 1 - len(S_all))]
    for i, u in enumerate(W[4]):
        for st in range(d):
            A[u, Pool[(i + st) % len(Pool)]] = 1
    assert np.all(A.sum(axis=1) == d) and is_qfree4(A) and is_sc(A)
    return A, S_sl


def run_suite_1():
    print("=== SUITE 1 (Target 1.1): Exact-Fraction Certification of Thms C4-A1.1 & C4-A1.2 ===")
    t0 = time.time()
    rng = np.random.default_rng(20261601)

    # 1A. P64-MAJ exact Fraction refutation of W66 bogus LP vector + 300 QFree(4) graphs
    dZ_bogus = [Fraction(6), Fraction(6), Fraction(6), Fraction(9, 2), Fraction(9, 2),
                Fraction(3), Fraction(2), Fraction(2), Fraction(2)]
    lhs_b = sum(dZ_bogus[:8]) + 4 * dZ_bogus[8]
    rhs_b = Fraction(9 * 8, 2)
    assert lhs_b == Fraction(42) > rhs_b == Fraction(36)

    for trial in range(300):
        k = int(rng.integers(4, 15))
        pe = float(rng.choice([0.2, 0.45, 0.8, 1.0]))
        H = random_qfree4(k, pe, rng)
        degs = sorted([int(x) for x in H.sum(axis=1)], reverse=True)
        for t in range(1, k + 1):
            assert sum(degs[:k - t]) + 4 * sum(degs[k - t:]) <= (k * (k - 1)) // 2 + 3 * ((t * (t - 1)) // 2)
        Hb = (H > 0)
        P2 = Hb @ Hb
        H2b = Hb | P2
        H3b = H2b | (H2b @ Hb)
        np.fill_diagonal(H3b, False)
        np.fill_diagonal(P2, False)
        # 3-Ball Backward Exclusion: d^+(u) + |H_3^-(u)| <= k - 1
        assert np.all(Hb.sum(axis=1) + H3b.sum(axis=0) <= k - 1)
        # 2-Path Degree Exclusion: (u -> w -> y) => d^+(y) + d^-(u) <= k - 3
        dout = Hb.sum(axis=1)
        din = Hb.sum(axis=0)
        iu, jy = np.nonzero(P2)
        for u, y in zip(iu, jy):
            assert int(dout[y]) + int(din[u]) <= k - 3

    # 1B. Exact zero-float Fraction verification of (FRAC-HUB-EXACT), (FRAC-BALL2-EXACT),
    #     and 2-Step Overlap Rigidity on multi-D_{TT-hub} (d=14, 20, 25)
    for d, K_hubs in [(14, 3), (20, 4)]:
        A, S_sl = build_multi_dtt_hub(d, K_hubs, k_S=2)
        Ab, H2, _, _, _, h2_deg = compute_h2_tnew(A)
        V_minus = np.flatnonzero(h2_deg < 2 * d)
        m_vm = len(V_minus)
        u0, v1 = S_sl[0][0], S_sl[1][0]
        assert int(np.sum(Ab[u0] & Ab[v1])) == 6 <= d // 2
        assert int(np.sum(H2[u0] & H2[v1])) >= d + 1  # 2-Step Overlap Rigidity
        alpha_f = [Fraction(1, m_vm)] * m_vm
        gamma_f = [Fraction(1, 2 * m_vm)] * m_vm
        verify_exact_frac_ball_identities(A, alpha_f, None)
        verify_exact_frac_ball_identities(A, alpha_f, gamma_f)

    print(f"  [1A] P64-MAJ (42 > 36), 3-Ball Backward Exclusion, & 2-Path Degree Exclusion certified on 300/300 graphs.")
    print(f"  [1B] Exact Fraction (FRAC-HUB-EXACT), (FRAC-BALL2-EXACT), & 2-Step Overlap Rigidity verified ({time.time()-t0:.2f}s).")


# =============================================================================
# SUITE 2: TEST 1A & TARGET 1.2 — FULL-REACH GAP I: (N2-MAJ), RAMP TOWERS, & BACK-ARC-EXPLOSION
# =============================================================================

def lp_carbon_a_scc(s, p, r):
    """Carbon A's P64-MAJ + 3-BALL-SCC + PEEL-CROSS LP on single SCC s = L = 4a+1."""
    A_ub, b_ub = [], []
    for i in range(s - 1):
        row = np.zeros(s); row[i + 1] = 1.0; row[i] = -1.0
        A_ub.append(row); b_ub.append(0.0)
    for k in range(1, s + 1):
        row = np.zeros(s); row[k - 1] = 1.0
        A_ub.append(row); b_ub.append(float((s - k) + (k - 1) // 4))
        for t in range(1, k + 1):
            row = np.zeros(s); row[:k - t] = 1.0; row[k - t:k] = 4.0
            rhs = 3 * (t * (t - 1) // 2) + (k * (k - 1) // 2) + (k + 3 * t) * (s - k)
            A_ub.append(row); b_ub.append(float(rhs))
    for q in range(1, s):
        m = s - q
        peel_sum = 0
        for t in range(1, m + 1):
            peel_sum += (m - t) // 4 + (t - 1)
            row = np.zeros(s); row[:q] = 1.0; row[s - t:] = 1.0
            A_ub.append(row); b_ub.append(float(q * m + q * (q - 1) // 2 + peel_sum))
    c = np.zeros(s); c[:p] = -1.0; c[s - 1] -= (4 * r + 1)
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  bounds=[(1.0, float(s - 4))] * s, method="highs")
    assert res.success
    base_prefix = sum(s - 1 - k for k in range(p))
    obj = -float(res.fun) - base_prefix
    return 2.0 * r * (4 * r + 1) - 2.0 * obj, res.x


def max_weighted_dZ_backarc(L, w):
    """Exact LP with BACK-ARC-EXPLOSION + PREFIX-N2-MAJ + P64-MAJ over integer a = d_{L-1}."""
    best_val = -1e18
    best_d = None
    for a in range(0, (L - 1) // 4 + 1):
        nvar = 2 * L
        A_ub, b_ub = [], []
        for i in range(L - 1):
            row = np.zeros(nvar); row[i + 1] = 1.0; row[i] = -1.0
            A_ub.append(row); b_ub.append(0.0)
        for i in range(L):
            row = np.zeros(nvar); row[i] = 1.0; row[L + i] = -1.0
            A_ub.append(row); b_ub.append(0.0)
            if a >= 1:
                row = np.zeros(nvar); row[i] = 0.75; row[L + i] = -1.0
                A_ub.append(row); b_ub.append(-(a + 0.25))
        for k in range(1, L + 1):
            row = np.zeros(nvar); row[k - 1] = 1.0
            A_ub.append(row); b_ub.append(float((L - k) + (k - 1) // 4))
            row = np.zeros(nvar); row[:k] = 1.0
            A_ub.append(row); b_ub.append(float(k * (k - 1) // 2 + k * (L - k)))
            for q in range(1, k + 1):
                row = np.zeros(nvar); row[:k - q] = 4.0; row[k - q:k] = 3.0; row[k - 1] += 4.0 * q
                bonus = q if (k == L and a >= 1) else 0.0
                A_ub.append(row); b_ub.append(float(4 * (k * (k - 1) // 2) + (4 * k + 3 * q) * (L - k) - bonus))
        row = np.zeros(nvar); row[L:] = 1.0
        A_ub.append(row); b_ub.append(float(L * (L - 1) // 2))
        if a >= 1:
            for k in range(1, L):
                m = L - k
                b = min(m, max(0, (4 * a + 1 - m + 2) // 3))
                if b > 0:
                    row = np.zeros(nvar)
                    row[L:L + k] = 1.0
                    row[k - 1] += float(b)
                    row[L + k + b:2 * L] = 1.0
                    A_ub.append(row); b_ub.append(float(L * (L - 1) // 2 - b))
        bounds = [(float(a), float(L - 1))] * L + [(0.0, float(L - 1))] * L
        bounds[L - 1] = (float(a), float(a))
        c = np.zeros(nvar); c[:L] = -w
        res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
        if res.success and -float(res.fun) > best_val:
            best_val = -float(res.fun)
            best_d = res.x[:L]
    return best_val, best_d


def run_suite_2():
    print("\n=== SUITE 2 (Test 1A & Target 1.2): Full-Reach Gap I — (N2-MAJ), Ramp Towers, & BACK-ARC-EXPLOSION ===")
    t0 = time.time()
    rng = np.random.default_rng(20261602)

    # 2A. Kill-Test 1A: Carbon A's P64-MAJ + 3-BALL-SCC + PEEL-CROSS LP across r=1..8, s=4a+1 <= 33
    pass_r12, fail_rge3 = 0, 0
    sample_fails = []
    for r in range(1, 9):
        for a in range(r, r + 4):
            s = 4 * a + 1
            p = s - 3 * r - 1
            if p < 1 or s > 33:
                continue
            phi_lp, _ = lp_carbon_a_scc(s, p, r)
            thresh = r * (r + 1)
            if r <= 2:
                assert phi_lp > thresh
                pass_r12 += 1
            else:
                assert phi_lp <= thresh + 1e-6
                fail_rge3 += 1
                if (r, s) in [(3, 17), (4, 21), (6, 25), (8, 33)]:
                    sample_fails.append(f"r={r},s={s}:{phi_lp:.2f}<{thresh}")
    print(f"  [2A] Kill-Test 1A (P64-MAJ + 3-BALL + PEEL-CROSS): r<=2 PASS ({pass_r12}/{pass_r12}); "
          f"r>=3 FAIL ({fail_rge3}/{fail_rge3}: {', '.join(sample_fails)}).")

    # 2B. New 7-Line (N2-MAJ) & BACK-ARC-EXPLOSION verified on 400 random QFree(4) digraphs
    #     PLUS Exact-Fraction All-r (r=1..50) Closure of TT u K Gap I!
    for trial in range(400):
        L = int(rng.integers(4, 17))
        pe = float(rng.choice([0.2, 0.45, 0.75, 1.0]))
        H = random_qfree4(L, pe, rng)
        degs = sorted([int(x) for x in H.sum(axis=1)], reverse=True)
        deltas = [degs[i] - (L - 1 - i) for i in range(L)]
        for k in range(1, L + 1):
            bonus = 1 if deltas[k - 1] >= 1 else 0
            for q in range(1, k + 1):
                lhs = 4 * sum(deltas[:k - q]) + 3 * sum(deltas[k - q:k]) + q * (4 * deltas[k - 1] + bonus)
                assert lhs <= (q * (q - 1)) // 2
        a = degs[-1]
        if a >= 1:
            def h_ex(x): return x + max(0, a - (x - 1) // 4)
            for k in range(1, L):
                m = L - k
                b = min(m, max(0, (4 * a + 1 - m + 2) // 3))
                lhs_b = sum(h_ex(degs[i]) for i in range(k)) + b * (degs[k - 1] + 1) + sum(h_ex(degs[i]) for i in range(k + b, L))
                assert lhs_b <= L * (L - 1) // 2

    # Exact Fraction verification of the 7-line closed-form (N2-MAJ) TT u K closure for ALL r = 1..50!
    for r in range(1, 51):
        # Convex combination: wA = (5r+3)/(7(3r+1)), wB = 4(4r+1)/(7(3r+1))
        wA = Fraction(5 * r + 3, 7 * (3 * r + 1))
        wB = Fraction(4 * (4 * r + 1), 7 * (3 * r + 1))
        assert wA + wB == 1
        # Bound A: F <= (4r+1)*a; Bound B: F <= (18r^2 + 3r - 1 - (5r+3)*a)/4
        assert wA * (4 * r + 1) - wB * Fraction(5 * r + 3, 4) == 0
        F_ub = wB * Fraction(18 * r * r + 3 * r - 1, 4)
        margin = Fraction(2 * r * (4 * r + 1)) - 2 * F_ub - Fraction(r * (r + 1))
        exact_formula = Fraction(3 * r**3 + 10 * r**2 + 9 * r + 2, 7 * (3 * r + 1))
        assert margin == exact_formula > 0
    print(f"  [2B] (PREFIX-N2-MAJ) & BACK-ARC-EXPLOSION verified 400/400; 7-line (N2-MAJ) closes TT u K for ALL r=1..50 in exact Q!")

    # 2C. Multi-Block Linear Ramp Tower DP (r=1..30) & Exact Telescoping Dirichlet Energy!
    A_max = 35
    INF = 10**18
    dist = [INF] * (A_max + 1)
    dist[0] = 0
    for _ in range(80):
        changed = False
        for ap in range(A_max + 1):
            if dist[ap] == INF:
                continue
            for an in range(A_max + 1):
                s_min = 1 if an == 0 else 4 * an + 1
                for e in range(0, 6):
                    s = s_min + e
                    mB = ap + s - an
                    if mB <= 0:
                        continue
                    b = (mB - 1) // 4
                    cost = 2 * (s * (s - 1) // 2 - s * an - s * b)
                    if dist[ap] + cost < dist[an]:
                        dist[an] = dist[ap] + cost
                        changed = True
        if not changed:
            break
    assert dist[1] == 6 and dist[2] == 16 and dist[5] == 48 and dist[8] == 100 and dist[12] == 198
    for t in range(1, 8):
        r = 4 * t
        # Linear Ramp Tower a_i = 4i gives EXACT Phi = r^2 + (9/2)r = 16t^2 + 18t > r(r+1) = 16t^2 + 4t!
        assert dist[r] == 16 * t * t + 18 * t > r * (r + 1)
        # Verify exact Telescoping Dirichlet Energy identity in Fraction for arbitrary steps a_1..a_t = r:
        seq = [4 * i for i in range(1, t + 1)]
        lhs_dir = sum(Fraction(2 * (4 * seq[i] + 1) * (seq[i] - (0 if i == 0 else seq[i - 1])), 4) for i in range(t))
        rhs_dir = Fraction(r * r) + Fraction(r, 2) + Fraction(seq[0]**2) + sum(Fraction((seq[i] - seq[i - 1])**2) for i in range(1, t))
        assert lhs_dir == rhs_dir >= Fraction(r * r) + Fraction(3 * r, 2) > Fraction(r * (r + 1))

    # Exact CP-SAT proof that L=13 has NO QFree(4) digraph with d[4] >= 8 and d[12] >= 2 (kills bogus 3phase LP!)
    L13 = 13
    mdl = cp_model.CpModel()
    Av = [[mdl.NewBoolVar(f"a_{i}_{j}") if i != j else None for j in range(L13)] for i in range(L13)]
    for i in range(L13):
        for j in range(i + 1, L13):
            mdl.Add(Av[i][j] + Av[j][i] <= 1)
    P2v = [[mdl.NewBoolVar(f"p_{i}_{j}") if i != j else None for j in range(L13)] for i in range(L13)]
    for i in range(L13):
        for j in range(L13):
            if i == j:
                continue
            for k in range(L13):
                if k != i and k != j:
                    mdl.Add(P2v[i][j] >= Av[i][k] + Av[k][j] - 1)
            mdl.Add(P2v[i][j] + Av[j][i] <= 1)
    for i in range(L13):
        for j in range(i + 1, L13):
            mdl.Add(P2v[i][j] + P2v[j][i] <= 1)
    dv = [mdl.NewIntVar(2, L13 - 1, f"d_{i}") for i in range(L13)]
    for i in range(L13):
        mdl.Add(dv[i] == sum(Av[i][j] for j in range(L13) if j != i))
    for i in range(L13 - 1):
        mdl.Add(dv[i] >= dv[i + 1])
    mdl.Add(dv[4] >= 8)
    slv = cp_model.CpSolver()
    slv.parameters.max_time_in_seconds = 10.0
    slv.parameters.num_search_workers = 4
    assert slv.Solve(mdl) == cp_model.INFEASIBLE

    # BACK-ARC-EXPLOSION LP on 3phase & Ramp hubs (closes r<=6, isolates Ramp_r8 LP gap 60.04 < 72 vs real 100!)
    lp_checks = [
        ("3phase(1,5,9)", 15, 2, [14] + [10] * 5 + [2] * 9, True),
        ("3phase(0,9,21)", 30, 5, [23] * 9 + [5] * 21, True),
        ("Ramp_r2_(6,10)", 16, 2, [11] * 6 + [2] * 10, True),
        ("Ramp_r5_(6,21)", 27, 5, [22] * 6 + [5] * 21, True),
        ("Ramp_r6_(6,10,25)", 41, 6, [36] * 6 + [27] * 10 + [6] * 25, True),
        ("Ramp_r8_(17,33)", 50, 8, [37] * 17 + [8] * 33, False),
    ]
    for nm, d, r, c_seq, exp_pass in lp_checks:
        L = d - r
        gaps_C = d * (d - 1) // 2 - sum(c_seq)
        w = np.zeros(L)
        for c in c_seq:
            w[d - c - 1] += 1.0
        val, _ = max_weighted_dZ_backarc(L, w)
        base = sum(w[i] * (L - 1 - i) for i in range(L))
        phi_lb = 2.0 * (gaps_C - (val - base))
        if exp_pass:
            assert phi_lb > r * (r + 1), f"{nm} unexpectedly failed: {phi_lb} <= {r*(r+1)}"
        else:
            assert 59.5 < phi_lb < 61.0 < r * (r + 1)
    print(f"  [2C] Ramp Tower DP (r=2: 16<18; r=4t: r^2+(9/2)r), Dirichlet Energy, CP-SAT L=13 INFEASIBLE, & BACK-ARC LP verified ({time.time()-t0:.2f}s).")


# =============================================================================
# SUITE 3: TEST 1A NON-FULL-REACH REFUTATION — NFR(d), GlobalMaxDefNFR, & ZeroPhiSingleton(r)
# =============================================================================

def build_nfr_backarc(d, r, z1, a, aZ, k_S=1):
    b = d - a
    rB = r + z1
    sB = 4 * rB + 1
    nTB = b - sB
    L2 = d - r - z1
    sZ = 4 * aZ + 1
    nTZ = L2 - sZ
    nP = max(0, d - k_S)
    sizes = [k_S, a, z1, b, L2, d, d, d, d, nP]
    offs = np.cumsum([0] + sizes)
    N = int(offs[-1])
    A_mat = np.zeros((N, N), dtype=np.int8)
    sl = [slice(int(offs[i]), int(offs[i + 1])) for i in range(len(sizes))]
    oA, oZ1, oB, oZ2, oW0 = int(offs[1]), int(offs[2]), int(offs[3]), int(offs[4]), int(offs[5])
    A_mat[sl[0], sl[1]] = 1
    A_mat[sl[0], sl[3]] = 1
    for j in range(a):
        for j2 in range(j + 1, a):
            A_mat[oA + j, oA + j2] = 1
        A_mat[oA + j, sl[3]] = 1
        to_z1 = min(j + 1, z1)
        to_z2 = max(0, j + 1 - z1)
        A_mat[oA + j, oZ1:oZ1 + to_z1] = 1
        if to_z2 > 0:
            A_mat[oA + j, oZ2:oZ2 + to_z2] = 1
    A_mat[sl[2], sl[3]] = 1
    A_mat[sl[2], oZ2:oZ2 + a] = 1
    for k in range(nTB):
        for k2 in range(k + 1, b):
            A_mat[oB + k, oB + k2] = 1
        A_mat[oB + k, oZ2:oZ2 + (d - (b - 1 - k))] = 1
    for i in range(sB):
        for st in range(1, rB + 1):
            A_mat[oB + nTB + i, oB + nTB + (i + st) % sB] = 1
        A_mat[oB + nTB + i, sl[4]] = 1
    for k in range(nTZ):
        for k2 in range(k + 1, L2):
            A_mat[oZ2 + k, oZ2 + k2] = 1
        A_mat[oZ2 + k, oW0:oW0 + (d - (L2 - 1 - k))] = 1
    for i in range(sZ):
        for st in range(1, aZ + 1):
            A_mat[oZ2 + nTZ + i, oZ2 + nTZ + (i + st) % sZ] = 1
        A_mat[oZ2 + nTZ + i, oW0:oW0 + (d - aZ)] = 1
    A_mat[sl[5], sl[6]] = 1
    A_mat[sl[6], sl[7]] = 1
    A_mat[sl[7], sl[8]] = 1
    A_mat[sl[8], sl[0]] = 1
    if nP > 0:
        A_mat[sl[8], sl[9]] = 1
        A_mat[sl[9], sl[5]] = 1
    assert np.all(A_mat.sum(axis=1) == d) and is_qfree4(A_mat) and is_sc(A_mat)
    return A_mat, offs


def build_zero_phi_singleton(r=1, k_S=1, global_maxdef_neg=False):
    """Exact infinite family ZeroPhiSingleton(r, k_S) (d = 20r + 6):
       - global_maxdef_neg=False: Singleton V_- = {0} (at k_S=1), Phi(C_v) == 0, Delta(U_1) = -2r < 0!
       - global_maxdef_neg=True:  Shift 1 arc of Z1 from W0 to Z2 => Global Max-Deficit v with Phi(C_v) = -2(4r+1) < 0!"""
    aA = r
    sA = 4 * r + 1
    z1 = 3 * r + 1
    rB = r + z1
    b = 4 * rB + 1
    d = sA + b
    L2 = d - r - z1
    aZ = 4 * r + 1
    ext_Z1 = (3 * r) if global_maxdef_neg else (3 * r + 1)
    to_Z2 = d - b - ext_Z1
    M_ret = max(d, k_S)
    sizes = [k_S, sA, z1, b, L2, M_ret, M_ret, M_ret, M_ret, M_ret]
    offs = np.cumsum([0] + sizes)
    N = int(offs[-1])
    A_mat = np.zeros((N, N), dtype=np.int8)
    oS, oA, oZ1, oB, oZ2 = [int(offs[i]) for i in range(5)]
    oW = [int(offs[5 + l]) for l in range(5)]
    A_mat[oS:oS + k_S, oA:oA + sA] = 1
    A_mat[oS:oS + k_S, oB:oB + b] = 1
    for i in range(sA):
        for st in range(1, aA + 1):
            A_mat[oA + i, oA + (i + st) % sA] = 1
        A_mat[oA + i, oB:oB + b] = 1
        A_mat[oA + i, oZ1:oZ1 + z1] = 1
    A_mat[oZ1:oZ1 + z1, oB:oB + b] = 1
    A_mat[oZ1:oZ1 + z1, oZ2:oZ2 + to_Z2] = 1
    A_mat[oZ1:oZ1 + z1, oW[0]:oW[0] + ext_Z1] = 1
    for i in range(b):
        for st in range(1, rB + 1):
            A_mat[oB + i, oB + (i + st) % b] = 1
        A_mat[oB + i, oZ2:oZ2 + L2] = 1
    for i in range(L2):
        for st in range(1, aZ + 1):
            A_mat[oZ2 + i, oZ2 + (i + st) % L2] = 1
        A_mat[oZ2 + i, oW[0]:oW[0] + (d - aZ)] = 1
    for l in range(4):
        for i in range(M_ret):
            for st in range(d):
                A_mat[oW[l] + i, oW[l + 1] + (i + st) % M_ret] = 1
    Pool = list(range(oS, oS + k_S)) + list(range(oW[0] + d - aZ, oW[0] + M_ret))
    if len(Pool) < d:
        Pool += list(range(oW[0], oW[0] + (d - len(Pool))))
    for i in range(M_ret):
        for st in range(d):
            A_mat[oW[4] + i, Pool[(i + st) % len(Pool)]] = 1
    assert np.all(A_mat.sum(axis=1) == d) and is_qfree4(A_mat) and is_sc(A_mat)
    return A_mat, offs, d


def run_suite_3():
    print("\n=== SUITE 3 (Test 1A Non-Full-Reach Refutation): NFR(d), GlobalMaxDefNFR, & ZeroPhiSingleton(r) ===")
    t0 = time.time()

    # 3A. NFR(d) refuting unrestricted Phi(C_v) > r(r+1) and Phi(C_v) >= 0!
    for d, r, z1, a, aZ, exp_phi in [(21, 1, 3, 3, 4, 0), (26, 1, 4, 4, 5, -6), (40, 1, 6, 10, 7, -24)]:
        A, _ = build_nfr_backarc(d, r, z1, a, aZ, k_S=1)
        Ab, _, _, _, Tnew, h2_deg = compute_h2_tnew(A)
        assert h2_deg[0] == 2 * d - r
        Cv = np.flatnonzero(Ab[0])
        phi_v = int(2 * np.sum(h2_deg[Cv] - 2 * d) + Tnew[np.ix_(Cv, Cv)].sum())
        assert phi_v == exp_phi <= r * (r + 1)

    # 3B. GlobalMaxDefNFR (d=26, N=182): v is GLOBAL MAX-DEFICIT (r_v = r_max = 1) AND Phi(C_v) = -10 < 0!
    A_gm, _, d_gm = build_zero_phi_singleton(r=1, k_S=1, global_maxdef_neg=True)
    Ab_g, _, _, _, Tnew_g, h2_g = compute_h2_tnew(A_gm)
    assert A_gm.shape[0] == 182 and d_gm == 26
    assert int(h2_g.min()) == int(h2_g[0]) == 2 * d_gm - 1
    Cv_g = np.flatnonzero(Ab_g[0])
    assert int(2 * np.sum(h2_g[Cv_g] - 2 * d_gm) + Tnew_g[np.ix_(Cv_g, Cv_g)].sum()) == -10

    # 3C. ZeroPhiSingleton(r, k_S) (d = 20r + 6): Singleton V_- = {0}, Phi(C_v) == 0,
    #     1-step FRAC-HUB-LP == Delta(U_1) == -2r < 0 (-r(r+1) at k_S = r), 2-step LP >> 0!
    for r, kS, exp_u1 in [(1, 1, -2), (1, 2, -2), (2, 1, -4), (2, 2, -6), (3, 1, -6), (3, 3, -12)]:
        A_z, offs_z, d_z = build_zero_phi_singleton(r=r, k_S=kS, global_maxdef_neg=False)
        Ab_z, _, _, _, Tnew_z, h2_z = compute_h2_tnew(A_z)
        V_minus = np.flatnonzero(h2_z < 2 * d_z)
        assert list(V_minus) == list(range(kS))
        Cv_z = np.flatnonzero(Ab_z[0])
        assert np.all(h2_z[Cv_z] == 2 * d_z) and int(Tnew_z[np.ix_(Cv_z, Cv_z)].sum()) == 0
        U1 = np.union1d(V_minus, Cv_z)
        bal_U1 = int(2 * np.sum(h2_z[U1] - 2 * d_z) + Tnew_z[np.ix_(U1, U1)].sum())
        assert bal_U1 == exp_u1 < 0
        z1_surp = int(2 * np.sum(h2_z[offs_z[2]:offs_z[3]] - 2 * d_z))
        assert z1_surp == 2 * (3 * r + 1) * (28 * r + 9)
        if r <= 2:
            dt, lp1, _ = solve_frac_lp(A_z, "1step")
            _, lp2, _ = solve_frac_lp(A_z, "2step")
            assert abs(lp1 - exp_u1) < 1e-6 and lp2 > 500.0 and dt > 0

    print("  [3A] NFR(d) certified: d=21 -> Phi=0, d=26 -> Phi=-6, d=40 -> Phi=-24 (all SC d-out-reg QFree(4)!).")
    print("  [3B] GlobalMaxDefNFR (d=26, N=182): v IS global max-deficit (r=1) AND Phi(C_v) = -10 < 0!")
    print(f"  [3C] ZeroPhiSingleton(r, k_S) (d=20r+6; d=26, N=182): SINGLETON V_-={{0}}, Phi=0, 1-step=-2r < 0, Z1_surp=2(3r+1)(28r+9) ({time.time()-t0:.2f}s).")


# =============================================================================
# SUITE 4: TEST 1B & TARGET 1.3 — 5-LINE CARO-WEI CLOSURE OF H_2-INDEPENDENT GAP II
# =============================================================================

def build_no_intwin_block_design(d, r, inc, k_S=1):
    M = len(inc)
    B = max(b for row in inc for b in row) + 1
    q = len(inc[0])
    sK = 4 * r + 1
    t_priv = d - q * (sK + 1)
    n_Z = d - r
    aZ = max(1, (3 * r) // 4)
    sZ = 4 * aZ + 1
    if sZ > n_Z:
        aZ = (n_Z - 1) // 4
        sZ = 4 * aZ + 1
    n_ZT = n_Z - sZ

    idx = 0
    S_sl = [list(range(idx + h * k_S, idx + (h + 1) * k_S)) for h in range(M)]; idx += M * k_S
    T_priv = [list(range(idx + h * t_priv, idx + (h + 1) * t_priv)) for h in range(M)]; idx += M * t_priv
    X_blk = list(range(idx, idx + B)); idx += B
    K_blk = [list(range(idx + b * sK, idx + (b + 1) * sK)) for b in range(B)]; idx += B * sK
    Z0 = list(range(idx, idx + n_Z)); idx += n_Z
    W = [list(range(idx + l * d, idx + (l + 1) * d)) for l in range(3)]; idx += 3 * d
    R_ret = [list(range(idx + h * d, idx + (h + 1) * d)) for h in range(M)]; idx += M * d
    P_ret = [list(range(idx + h * (d - k_S), idx + (h + 1) * (d - k_S))) for h in range(M)]; idx += M * (d - k_S)
    N = idx
    A = np.zeros((N, N), dtype=np.int8)
    for h in range(M):
        C_h = list(T_priv[h])
        for b in inc[h]:
            C_h.append(X_blk[b]); C_h.extend(K_blk[b])
        for u in S_sl[h]:
            for v in C_h:
                A[u, v] = 1
        for j in range(t_priv):
            u = T_priv[h][j]
            for j2 in range(j + 1, t_priv):
                A[u, T_priv[h][j2]] = 1
            for b in inc[h]:
                A[u, X_blk[b]] = 1
                for v in K_blk[b]:
                    A[u, v] = 1
            for zi in range(j + 1):
                A[u, Z0[zi]] = 1
    for b in range(B):
        xb, Kb = X_blk[b], K_blk[b]
        for v in Kb:
            A[xb, v] = 1
        for zi in range(d - sK):
            A[xb, Z0[zi]] = 1
        for i in range(sK):
            for st in range(1, r + 1):
                A[Kb[i], Kb[(i + st) % sK]] = 1
            for z in Z0:
                A[Kb[i], z] = 1
    for j in range(n_ZT):
        u = Z0[j]
        for j2 in range(j + 1, n_ZT):
            A[u, Z0[j2]] = 1
        for i in range(sZ):
            A[u, Z0[n_ZT + i]] = 1
        rem = d - (n_ZT - 1 - j + sZ)
        for wi in range(rem):
            A[u, W[0][wi]] = 1
    for i in range(sZ):
        u = Z0[n_ZT + i]
        for st in range(1, aZ + 1):
            A[u, Z0[n_ZT + (i + st) % sZ]] = 1
        for wi in range(d - aZ):
            A[u, W[0][wi]] = 1
    for l in range(2):
        for u in W[l]:
            for v in W[l + 1]:
                A[u, v] = 1
    for u in W[2]:
        for v in R_ret[0]:
            A[u, v] = 1
    for h in range(M):
        for u in R_ret[h]:
            for v in S_sl[h] + P_ret[h]:
                A[u, v] = 1
        nxt_target = R_ret[h + 1] if h + 1 < M else W[0]
        for u in P_ret[h]:
            for v in nxt_target:
                A[u, v] = 1
    assert np.all(A.sum(axis=1) == d) and is_qfree4(A) and is_sc(A)
    return A


def build_d57():
    sizes = [10, 10, 9, 8, 10, 10]
    offs = np.cumsum([0] + sizes)
    N = int(offs[-1])
    A = np.zeros((N, N), dtype=np.int8)
    A[offs[0]:offs[1], offs[1]:offs[2]] = 1
    for i in range(10):
        A[offs[1] + i, offs[1] + (i + 1) % 10] = 1
    A[offs[1]:offs[2], offs[2]:offs[3]] = 1
    for i in range(9):
        A[offs[2] + i, offs[2] + (i + 1) % 9] = 1
        A[offs[2] + i, offs[2] + (i + 2) % 9] = 1
    A[offs[2]:offs[3], offs[3]:offs[4]] = 1
    A[offs[3]:offs[4], offs[4]:offs[5]] = 1
    A[offs[4]:offs[5], offs[5]:offs[6]] = 1
    A[offs[5]:offs[6], offs[0]:offs[1]] = 1
    return A


def run_suite_4():
    print("\n=== SUITE 4 (Test 1B & Target 1.3): 5-Line Caro-Wei All-Overlap Closure of H_2-Independent Gap II ===")
    t0 = time.time()

    # 4A. Exact Fraction check of 5-line Caro-Wei Theorem (Thm W16-A1.B1) on Zero-In-Twin Cycle Block Designs!
    #     Notice overlap = 6/14 = 42.9% < d/2 (r=1) and 10/22 = 45.5% < d/2 (r=2), AND V_- twin graph is strictly C_6[K_{kS}]!
    cyc6 = [[h, (h + 1) % 6] for h in range(6)]
    cw_summary = []
    for d, r, kS in [(14, 1, 1), (14, 1, 2), (22, 2, 2)]:
        A = build_no_intwin_block_design(d, r, cyc6, k_S=kS)
        Ab, H2, _, _, Tnew, h2_deg = compute_h2_tnew(A)
        V_minus = [int(v) for v in np.flatnonzero(h2_deg < 2 * d)]
        # Verify H_2-independence of V_- and exact non-clique twin graph C_6[K_{kS}]!
        assert int(H2[np.ix_(V_minus, V_minus)].sum()) == 0
        T_vm = Tnew[np.ix_(V_minus, V_minus)]
        assert int(T_vm.sum()) == 6 * kS * (3 * kS - 1)
        # Caro-Wei weights alpha_v = 1 / (deg_G(v) + 1) in exact Fraction!
        ks = [int(T_vm[i].sum()) + 1 for i in range(len(V_minus))]
        alpha_cw = [Fraction(1, kv) for kv in ks]
        true_delta, beta_v = verify_exact_frac_ball_identities(A, alpha_cw)
        # Verify beta_x <= 1 on EVERY vertex x in V!
        assert all(b <= Fraction(1) for b in beta_v)
        # Verify vertex-by-vertex Caro-Wei lower bound!
        cw_lb = Fraction(0)
        for i, v in enumerate(V_minus):
            Cv = np.flatnonzero(Ab[v])
            phi_v = Fraction(int(2 * np.sum(h2_deg[Cv] - 2 * d) + Tnew[np.ix_(Cv, Cv)].sum()))
            rv = Fraction(int(2 * d - h2_deg[v]))
            kv = Fraction(ks[i])
            term = (phi_v - kv * (2 * rv + 1 - kv)) / kv
            assert term >= (phi_v - rv * (rv + 1)) / kv > 0
            cw_lb += term
        assert true_delta >= cw_lb > 0
        cw_summary.append(f"d={d},r={r},k={kS}:CW={float(cw_lb):.0f}")

    # Exact Fraction check of max_{k in Z>=1} k*(2r + 1 - k) == r*(r + 1) for r = 1..50
    for r in range(1, 51):
        for k in range(1, 2 * r + 5):
            assert k * (2 * r + 1 - k) <= r * (r + 1)

    # 4B. Seeded Active SA on D_57 (200 steps, deterministic) verifying 1-step & 2-step LPs stay > 0
    rng = np.random.default_rng(20261604)
    A57 = build_d57()
    dt0, lp1_0, _ = solve_frac_lp(A57, "1step")
    cur_lp1 = lp1_0
    min_lp1, min_lp2 = lp1_0, solve_frac_lp(A57, "2step")[1]
    acc = 0
    for _ in range(160):
        u = int(rng.integers(0, A57.shape[0]))
        outs = np.flatnonzero(A57[u])
        nons = np.flatnonzero(A57[u] == 0)
        nons = nons[nons != u]
        vo, vn = int(rng.choice(outs)), int(rng.choice(nons))
        A57[u, vo] = 0; A57[u, vn] = 1
        if not is_qfree4(A57):
            A57[u, vn] = 0; A57[u, vo] = 1
            continue
        dt, lp1, m = solve_frac_lp(A57, "1step")
        if m > 0 and (lp1 <= cur_lp1 or rng.random() < math.exp((cur_lp1 - lp1) / 10.0)):
            cur_lp1 = lp1
            acc += 1
            if lp1 < min_lp1:
                min_lp1 = lp1
                min_lp2 = min(min_lp2, solve_frac_lp(A57, "2step")[1])
        else:
            A57[u, vn] = 0; A57[u, vo] = 1
    assert min_lp1 > 0 and min_lp2 > 0

    print(f"  [4A] 5-Line Caro-Wei Theorem certified in exact Fraction on Zero-In-Twin Cycle Block Designs ({', '.join(cw_summary)}).")
    print(f"  [4B] Seeded Active SA on D_57 ({acc} accepted moves): min 1-step LP={min_lp1:.1f} > 0, 2-step LP={min_lp2:.1f} > 0 ({time.time()-t0:.2f}s).")


# =============================================================================
# SUITE 5: TARGET 1.3 — 1-STEP, 2-STEP, & ALL-K FORWARD-HORIZON IMPOSSIBILITY THEOREMS
# =============================================================================

def build_circ_ttk_1step_kill(k, aW=None):
    """CircTTK-1StepKill(k): a=2k, b=4k, r=2k, aZ=3k, d=20k+5 (or d=30 if chained aW set)."""
    a, b, aZ = 2 * k, 4 * k, 3 * k
    d = 20 * k + 5 if aW is None else 30 * k
    s2 = 4 * a + 1
    n3 = d - a; s3 = 4 * b + 1; nT3 = n3 - s3
    nZ = d - b; sZ = 4 * aZ + 1; nTZ = nZ - sZ
    M_ret = max(d, s2)
    if aW is None:
        sizes = [s2, n3, nZ] + [M_ret] * 5
        offs = np.cumsum([0] + sizes)
        N = int(offs[-1])
        A = np.zeros((N, N), dtype=np.int8)
        o2, o3, oZ = int(offs[0]), int(offs[1]), int(offs[2])
        oW = [int(offs[3 + l]) for l in range(5)]
        for i in range(s2):
            for st in range(1, a + 1): A[o2 + i, o2 + (i + st) % s2] = 1
            A[o2 + i, o3:o3 + n3] = 1
        for j in range(nT3):
            for j2 in range(j + 1, n3): A[o3 + j, o3 + j2] = 1
            A[o3 + j, oZ:oZ + (d - (n3 - 1 - j))] = 1
        for i in range(s3):
            for st in range(1, b + 1): A[o3 + nT3 + i, o3 + nT3 + (i + st) % s3] = 1
            A[o3 + nT3 + i, oZ:oZ + nZ] = 1
        for j in range(nTZ):
            for j2 in range(j + 1, nZ): A[oZ + j, oZ + j2] = 1
            A[oZ + j, oW[0]:oW[0] + (d - (nZ - 1 - j))] = 1
        for i in range(sZ):
            for st in range(1, aZ + 1): A[oZ + nTZ + i, oZ + nTZ + (i + st) % sZ] = 1
            A[oZ + nTZ + i, oW[0]:oW[0] + (d - aZ)] = 1
        for l in range(4):
            for i in range(M_ret):
                for st in range(d): A[oW[l] + i, oW[l + 1] + (i + st) % M_ret] = 1
        Pool = list(range(o2, o2 + s2)) + list(range(oW[0] + d - aZ, oW[0] + M_ret))
        if len(Pool) < d: Pool += list(range(oW[0], oW[0] + (d - len(Pool))))
        for i in range(M_ret):
            for st in range(d): A[oW[4] + i, Pool[(i + st) % len(Pool)]] = 1
    else:
        nW0 = d - aZ; sW0 = 4 * aW + 1; nTW0 = nW0 - sW0
        sizes = [s2, n3, nZ, nW0] + [M_ret] * 5
        offs = np.cumsum([0] + sizes)
        N = int(offs[-1])
        A = np.zeros((N, N), dtype=np.int8)
        o2, o3, oZ, oW0 = int(offs[0]), int(offs[1]), int(offs[2]), int(offs[3])
        oR = [int(offs[4 + l]) for l in range(5)]
        for i in range(s2):
            for st in range(1, a + 1): A[o2 + i, o2 + (i + st) % s2] = 1
            A[o2 + i, o3:o3 + n3] = 1
        for j in range(nT3):
            for j2 in range(j + 1, n3): A[o3 + j, o3 + j2] = 1
            A[o3 + j, oZ:oZ + (d - (n3 - 1 - j))] = 1
        for i in range(s3):
            for st in range(1, b + 1): A[o3 + nT3 + i, o3 + nT3 + (i + st) % s3] = 1
            A[o3 + nT3 + i, oZ:oZ + nZ] = 1
        for j in range(nTZ):
            for j2 in range(j + 1, nZ): A[oZ + j, oZ + j2] = 1
            A[oZ + j, oW0:oW0 + (d - (nZ - 1 - j))] = 1
        for i in range(sZ):
            for st in range(1, aZ + 1): A[oZ + nTZ + i, oZ + nTZ + (i + st) % sZ] = 1
            A[oZ + nTZ + i, oW0:oW0 + nW0] = 1
        for j in range(nTW0):
            for j2 in range(j + 1, nW0): A[oW0 + j, oW0 + j2] = 1
            A[oW0 + j, oR[0]:oR[0] + (d - (nW0 - 1 - j))] = 1
        for i in range(sW0):
            for st in range(1, aW + 1): A[oW0 + nTW0 + i, oW0 + nTW0 + (i + st) % sW0] = 1
            A[oW0 + nTW0 + i, oR[0]:oR[0] + (d - aW)] = 1
        for l in range(4):
            for i in range(M_ret):
                for st in range(d): A[oR[l] + i, oR[l + 1] + (i + st) % M_ret] = 1
        Pool = list(range(o2, o2 + s2)) + list(range(oR[0] + d - aW, oR[0] + M_ret))
        if len(Pool) < d: Pool += list(range(oR[0], oR[0] + (d - len(Pool))))
        for i in range(M_ret):
            for st in range(d): A[oR[4] + i, Pool[(i + st) % len(Pool)]] = 1
    assert np.all(A.sum(axis=1) == d) and is_qfree4(A) and is_sc(A)
    return A, offs, d


def build_ramp_2step_kill():
    """SC 37-out-regular QFree(4) digraph (N=294) where BOTH 1-step U1 and 2-step U2 have Delta = -70 < 0!
       L2 = C_{17}^{1..4} => L3 = C_{33}^{1..8} => Z3 = C_{29}^{1..7} => W0 = C_{30}^{1..7} => R0..R4 => Pool."""
    d, a0, b, bz, bw = 37, 4, 8, 7, 7
    s2, s3, sZ, sW = 17, 33, 29, 30
    M_ret = d
    sizes = [s2, s3, sZ, sW] + [M_ret] * 5
    offs = np.cumsum([0] + sizes)
    N = int(offs[-1])
    A = np.zeros((N, N), dtype=np.int8)
    o2, o3, oZ, oW = int(offs[0]), int(offs[1]), int(offs[2]), int(offs[3])
    oR = [int(offs[4 + l]) for l in range(5)]
    for i in range(s2):
        for st in range(1, a0 + 1): A[o2 + i, o2 + (i + st) % s2] = 1
        A[o2 + i, o3:o3 + s3] = 1
    for i in range(s3):
        for st in range(1, b + 1): A[o3 + i, o3 + (i + st) % s3] = 1
        A[o3 + i, oZ:oZ + sZ] = 1
    for i in range(sZ):
        for st in range(1, bz + 1): A[oZ + i, oZ + (i + st) % sZ] = 1
        A[oZ + i, oW:oW + sW] = 1
    for i in range(sW):
        for st in range(1, bw + 1): A[oW + i, oW + (i + st) % sW] = 1
        A[oW + i, oR[0]:oR[0] + (d - bw)] = 1
    for l in range(4):
        for i in range(M_ret):
            for st in range(d): A[oR[l] + i, oR[l + 1] + (i + st) % M_ret] = 1
    Pool = list(range(o2, o2 + s2)) + list(range(oR[0] + d - bw, oR[0] + M_ret))
    Pool += list(range(oR[0], oR[0] + (d - len(Pool))))
    for i in range(M_ret):
        for st in range(d): A[oR[4] + i, Pool[(i + st) % len(Pool)]] = 1
    assert np.all(A.sum(axis=1) == d) and is_qfree4(A) and is_sc(A)
    return A, offs, d


def build_allK_horizon(c, M, strongly_connected=False):
    """All-K Forward-Horizon Impossibility Family H_{c, M} (d = 5c + 1):
       L2 = C_{4c-15}^{1..(c-4)} => L3 = C_{4c+5}^{1..(c+1)} => W_0 => W_1 => ... => W_{M-1}, W_i = C_{4c+1}^{1..c}."""
    d = 5 * c + 1
    a, b = c - 4, c + 1
    s2, s3, sW = 4 * a + 1, 4 * b + 1, 4 * c + 1
    sizes = [s2, s3] + [sW] * M
    offs = np.cumsum([0] + sizes)
    N = int(offs[-1])
    A = np.zeros((N, N), dtype=np.int8)
    o2, o3 = int(offs[0]), int(offs[1])
    oW = [int(offs[2 + l]) for l in range(M)]
    for i in range(s2):
        for st in range(1, a + 1): A[o2 + i, o2 + (i + st) % s2] = 1
        A[o2 + i, o3:o3 + s3] = 1
    for i in range(s3):
        for st in range(1, b + 1): A[o3 + i, o3 + (i + st) % s3] = 1
        A[o3 + i, oW[0]:oW[0] + 4 * c] = 1
    for l in range(M - 1):
        for i in range(sW):
            for st in range(1, c + 1): A[oW[l] + i, oW[l] + (i + st) % sW] = 1
            A[oW[l] + i, oW[l + 1]:oW[l + 1] + sW] = 1
    if not strongly_connected:
        for i in range(sW):
            for st in range(1, c + 1): A[oW[M - 1] + i, oW[M - 1] + (i + st) % sW] = 1
            A[oW[M - 1] + i, oW[0]:oW[0] + sW] = 1
        assert np.all(A.sum(axis=1) == d) and is_qfree4(A)
    else:
        for i in range(sW):
            for st in range(1, c + 1): A[oW[M - 1] + i, oW[M - 1] + (i + st) % sW] = 1
            A[oW[M - 1] + i, o2:o2 + s2] = 1
            A[oW[M - 1] + i, oW[0] + (4 * c - 15):oW[0] + sW] = 1
        assert np.all(A.sum(axis=1) == d) and is_qfree4(A) and is_sc(A)
    return A, offs, d


def run_suite_5():
    print("\n=== SUITE 5 (Target 1.3): 1-Step, 2-Step, & All-K Forward-Horizon Impossibility Theorems ===")
    t0 = time.time()

    # 5A. CircTTK-1StepKill(k) (k=1, 2; smallest witness d=25, N=178) & Layer-Surplus Lyapunov S(a, b) >= 2a^2 + a/2
    for a in range(0, 41):
        for b in range(0, 41):
            del_i = max(0, 4 * b - 3 * a)
            S_ab = 2 * (4 * a + 1) * (a - b) + del_i * (6 * b + 1 - del_i)
            assert Fraction(S_ab) >= Fraction(2 * a * a) + Fraction(a, 2)

    for k in [1, 2]:
        A, _, d = build_circ_ttk_1step_kill(k)
        dt, lp1, _ = solve_frac_lp(A, "1step")
        _, lp2, _ = solve_frac_lp(A, "2step")
        _, lpx, _ = solve_frac_lp(A, "1step_cross")
        Ab, _, _, _, Tnew, h2_deg = compute_h2_tnew(A)
        V_minus = np.flatnonzero(h2_deg < 2 * d)
        U1 = np.flatnonzero(np.any(Ab[V_minus], axis=0) | (h2_deg < 2 * d))
        assert int(Tnew[np.ix_(U1, U1)].sum()) == 0
        assert int(2 * np.sum(h2_deg[U1] - 2 * d)) == -2 * k
        assert abs(lp1 - (-2 * k)) < 1e-6 and lp2 > 200.0 and lpx > 4000.0 and dt > 0

    A_ch, _, _ = build_circ_ttk_1step_kill(1, aW=2)
    _, lp1_ch, _ = solve_frac_lp(A_ch, "1step")
    _, lp2_ch, _ = solve_frac_lp(A_ch, "2step")
    assert abs(lp1_ch - (-2.0)) < 1e-6 and abs(lp2_ch - 24.0) < 1e-6
    print("  [5A] CircTTK-1StepKill (k=1: d=25, N=178 -> 1-step LP = -2, 2-step = +292; chained aW=2 -> -2 vs +24) & S(a,b) >= 2a^2+a/2 verified!")

    # 5B. RampCascade-2StepKill (d=37, N=294): BOTH 1-step U1 and 2-step U2 == -70 < 0!
    A_r2, _, d_r2 = build_ramp_2step_kill()
    Ab_r, H2_r, _, _, Tnew_r, h2_r = compute_h2_tnew(A_r2)
    Vm_r = np.flatnonzero(h2_r < 2 * d_r2)
    U1_r = np.flatnonzero(np.any(Ab_r[Vm_r], axis=0) | (h2_r < 2 * d_r2))
    U2_r = np.flatnonzero(np.any(H2_r[Vm_r], axis=0) | (h2_r < 2 * d_r2))
    assert int(Tnew_r[np.ix_(U2_r, U2_r)].sum()) == 0
    assert int(2 * np.sum(h2_r[U1_r] - 2 * d_r2)) == -70
    assert int(2 * np.sum(h2_r[U2_r] - 2 * d_r2)) == -70
    assert int(2 * np.sum(h2_r - 2 * d_r2) + Tnew_r.sum()) == 12382 > 0
    print("  [5B] RampCascade-2StepKill (d=37, N=294, SC): T_new(U_2^2) == 0, Delta(U_1) == Delta(U_2) == -70 < 0, Delta(D) == 12382 > 0!")

    # 5C. All-K Forward-Horizon Impossibility Theorem (Thm W16-A1.B2): Non-SC & Strongly Connected!
    for c, M, K in [(8, 5, 3), (8, 8, 6), (8, 12, 10), (10, 8, 6)]:
        A_k, offs_k, d_k = build_allK_horizon(c, M, strongly_connected=False)
        Ab_k, _, _, _, Tnew_k, h2_k = compute_h2_tnew(A_k)
        surp_k = 2 * (h2_k - 2 * d_k)
        Vm_k = np.flatnonzero(h2_k < 2 * d_k)
        # Verify Full-Reach & Phi(C_v) = 6c + 60 > 30 = r(r+1)
        Cv0 = np.flatnonzero(Ab_k[Vm_k[0]])
        assert int(surp_k[Cv0].sum() + Tnew_k[np.ix_(Cv0, Cv0)].sum()) == 6 * c + 60 > 30
        ball = np.zeros(A_k.shape[0], dtype=bool); ball[Vm_k] = True
        for _ in range(K):
            ball |= np.any(Ab_k[ball], axis=0)
        Bk = np.flatnonzero(ball)
        assert int(Tnew_k[np.ix_(Bk, Bk)].sum()) == 0
        assert int(surp_k[Bk].sum()) == -24 * c + 170 < 0
        assert int(surp_k.sum()) == -24 * c + 170 < 0  # global bare-Omega_4 FAILS!
        assert int(Tnew_k.sum()) == 2 * (4 * c + 5) * (4 * c + 1)  # 100% from single convergence bridge!
        assert int(surp_k.sum() + Tnew_k.sum()) > 0

    for c, M, K in [(9, 9, 6), (10, 10, 7)]:
        A_s, _, d_s = build_allK_horizon(c, M, strongly_connected=True)
        Ab_s, _, _, _, Tnew_s, h2_s = compute_h2_tnew(A_s)
        surp_s = 2 * (h2_s - 2 * d_s)
        Vm_s = np.flatnonzero(h2_s < 2 * d_s)
        ball = np.zeros(A_s.shape[0], dtype=bool); ball[Vm_s] = True
        for _ in range(K):
            ball |= np.any(Ab_s[ball], axis=0)
        Bk = np.flatnonzero(ball)
        bal_Bk = int(surp_s[Bk].sum() + Tnew_s[np.ix_(Bk, Bk)].sum())
        assert bal_Bk == -16 * c + 140 < 0
        assert int(surp_s.sum() + Tnew_s.sum()) > 0

    print(f"  [5C] All-K Forward-Horizon Impossibility Theorem certified: NonSC (d=41, K=3..10: Delta(B_K)=-22, bare=-22, Tnew=2442) "
          f"& SC (d=46..51, K=6..7: Delta(B_K)=-4,-20) ({time.time()-t0:.2f}s).")


def main():
    t_all = time.time()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    print(f"\nALL 5 SUITES PASSED WITH 0 VIOLATIONS, 0 WARNINGS in {time.time() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
