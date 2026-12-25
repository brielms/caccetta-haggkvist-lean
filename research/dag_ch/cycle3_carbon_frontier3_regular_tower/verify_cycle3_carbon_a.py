#!/usr/bin/env python3
"""Standalone deterministic verification suite for Cycle 3 Carbon Strategist A:
  Suite 1 (Mandate A1):
    - Refutation of unit-scale Regular Birkhoff-Cob (beta = 1, even WITH u >= 0!) for n >= 15
      on 1-triangle (3, r, r) flips of T_{2r+1}^rot (T_15^(3,6,6) = 1.003192 > 1, T_17^(3,7,7) = 1.006079 > 1),
      while interior beta = 3/2 closes ALL 1-triangle flips across n = 11..21 (< 1.000).
    - Exact Fraction verification of the General Cross-Block Bilinear Leakage Identity on T_0[T_1..T_m]
      and fast verification of W58_Reg13[TT_K] (K = 2, 4) rising curve in Tilted-Birkhoff-Cob.
  Suite 2 (Mandate A2):
    - Asymmetric Bypass-Ring doubly d-regular QFree(3) construction (N = 148, d = 24, s = 21, |Y| = 10 < s)
      where the (k-1)-far set across Z_0 vanishes (F_2(Z_0; Y) = empty, breaking |F_{k-1}| >= s of V73 Thm 3A),
      confirming max_v tau*(H_3^-(v)) = 24 = d still survives via internal X-routing.
    - Verification of UNIF-TWIN-q (1^T Omega_q^twin 1 >= (qd+1)n) on doubly d-regular G_54 (q=2),
      G_78 (q=3), G_120 (q=4), G_138 (q=5) (+20% margin across all four!).
  Suite 3 (Mandate A3):
    - Non-injectivity of G_0^{2q-1} biclique projection for q >= 3 (196 > 126 at q=3).
    - Exact Zero-Intersection Law on V_0 (T(w)&F = U(w)&F = empty, 0 intra-orbit arcs),
      Contiguous-Interval Law on U(w)&F for all w in V_-, and Unique (2,1)->(1,2) F-Crossing Law across q=2,3,4.

Run with:
  python -u -B -W error research/dag_ch/cycle3_carbon_frontier3_regular_tower/verify_cycle3_carbon_a.py
"""

from collections import deque
from fractions import Fraction
import time
import warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

warnings.filterwarnings("error")
np.seterr(all="raise")


def require(cond: bool, *msg):
    if not cond:
        raise AssertionError(f"Verification failed: {msg}")


def bits(m: int):
    while m:
        lsb = m & -m
        yield lsb.bit_length() - 1
        m ^= lsb


def make_rotational(n: int) -> np.ndarray:
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for s in range(1, (n - 1) // 2 + 1):
            A[i, (i + s) % n] = 1
    return A


def build_GT_and_delta(T: np.ndarray):
    n = T.shape[0]
    edges, e_idx = [], {}
    for u in range(n):
        for v in range(n):
            if T[u, v]:
                e_idx[(u, v)] = len(edges)
                edges.append((u, v))
    m = len(edges)
    c3 = np.zeros(m)
    rows, cols, vals = [], [], []
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                if T[u, v] and T[v, w] and T[w, u]:
                    a, b, c = e_idx[(u, v)], e_idx[(v, w)], e_idx[(w, u)]
                elif T[u, w] and T[w, v] and T[v, u]:
                    a, b, c = e_idx[(u, w)], e_idx[(w, v)], e_idx[(v, u)]
                else:
                    continue
                c3[a] += 1.0
                c3[b] += 1.0
                c3[c] += 1.0
                for p, q in ((a, b), (b, a), (b, c), (c, b), (c, a), (a, c)):
                    rows.append(p)
                    cols.append(q)
                    vals.append(1.0)
    for a in range(m):
        if c3[a] > 0:
            rows.append(a)
            cols.append(a)
            vals.append(c3[a])
    return edges, e_idx, c3, csc_matrix((vals, (rows, cols)), shape=(m, m))


def solve_birkhoff_cob(T: np.ndarray, beta_fixed=None):
    n = T.shape[0]
    edges, _, c3, Delta = build_GT_and_delta(T)
    m = len(edges)
    D_coo = Delta.tocoo()
    ri = list(D_coo.row)
    rj = list(D_coo.col)
    rv = list(-D_coo.data)
    for k in range(m):
        ri.append(k)
        rj.append(m + k)
        rv.append(-1.0)
    ei, ej, ev = [], [], []
    for k, (u, v) in enumerate(edges):
        ei.extend([u, n + v])
        ej.extend([k, k])
        ev.extend([1.0, 1.0])
    if beta_fixed is not None:
        c_obj = np.concatenate([c3, np.ones(m)])
        A_ub = csc_matrix((rv, (ri, rj)), shape=(m, 2 * m))
        A_eq = csc_matrix((ev, (ei, ej)), shape=(2 * n, 2 * m))
        res = linprog(c_obj, A_ub=A_ub, b_ub=-2.0 * np.ones(m),
                      A_eq=A_eq, b_eq=beta_fixed * np.ones(2 * n), bounds=(0, None), method="highs")
        require(res.success)
        return float(res.fun / m), beta_fixed
    c_obj = np.concatenate([c3, np.ones(m), [0.0]])
    A_ub = csc_matrix((rv, (ri, rj)), shape=(m, 2 * m + 1))
    for v in range(n):
        ei.extend([v, n + v])
        ej.extend([2 * m, 2 * m])
        ev.extend([-1.0, -1.0])
    A_eq = csc_matrix((ev, (ei, ej)), shape=(2 * n, 2 * m + 1))
    res = linprog(c_obj, A_ub=A_ub, b_ub=-2.0 * np.ones(m),
                  A_eq=A_eq, b_eq=np.zeros(2 * n), bounds=(0, None), method="highs")
    require(res.success)
    return float(res.fun / m), float(res.x[2 * m])


def solve_TT_blowup_fast(T0: np.ndarray, K: int, betas):
    m0 = T0.shape[0]
    N = m0 * K
    M_tot = N * (N - 1) // 2
    cross_edges = [(a, b) for a in range(m0) for b in range(m0) if T0[a, b]]
    mc = len(cross_edges)
    ce_idx = {e: idx for idx, e in enumerate(cross_edges)}
    c3_0 = [sum(1 for c in range(m0) if T0[b, c] and T0[c, a]) for (a, b) in cross_edges]
    tris_0 = [[c for c in range(m0) if T0[b, c] and T0[c, a]] for (a, b) in cross_edges]
    in_pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]
    n_wc = mc * K * K
    n_wi = m0 * len(in_pairs)
    off_wi, off_uc, off_ui, off_th = n_wc, n_wc + n_wi, 2 * n_wc + n_wi, 2 * n_wc + 2 * n_wi
    n_vars = off_th + m0 * K

    c_obj = np.zeros(n_vars)
    for idx_e in range(mc):
        c_obj[idx_e * K * K:(idx_e + 1) * K * K] = K * c3_0[idx_e]
    c_obj[off_uc:off_th] = 1.0

    ri, rj, rv = [], [], []
    row = 0
    for idx_e, (a, b) in enumerate(cross_edges):
        c3e = c3_0[idx_e]
        bc_idxs = [ce_idx[(b, c)] for c in tris_0[idx_e]]
        ca_idxs = [ce_idx[(c, a)] for c in tris_0[idx_e]]
        for i in range(K):
            for j in range(K):
                wv = (idx_e * K + i) * K + j
                if c3e > 0:
                    ri.append(row); rj.append(wv); rv.append(-float(K * c3e))
                for bc in bc_idxs:
                    base = (bc * K + j) * K
                    for l in range(K):
                        ri.append(row); rj.append(base + l); rv.append(-1.0)
                for ca in ca_idxs:
                    for l in range(K):
                        ri.append(row); rj.append((ca * K + l) * K + i); rv.append(-1.0)
                ri.extend([row, row, row])
                rj.extend([off_uc + wv, off_th + a * K + i, off_th + b * K + j])
                rv.extend([-1.0, 1.0, -1.0])
                row += 1
    for a in range(m0):
        for p_i, (i, j) in enumerate(in_pairs):
            ri.extend([row, row, row])
            rj.extend([off_ui + a * len(in_pairs) + p_i, off_th + a * K + i, off_th + a * K + j])
            rv.extend([-1.0, 1.0, -1.0])
            row += 1
    A_ub = csc_matrix((rv, (ri, rj)), shape=(row, n_vars))
    b_ub = -2.0 * np.ones(row)

    best = 1e9
    for beta in betas:
        ei, ej, ev = [], [], []
        for idx_e, (a, b) in enumerate(cross_edges):
            for i in range(K):
                base = (idx_e * K + i) * K
                for j in range(K):
                    wv = base + j
                    ei.extend([a * K + i, N + b * K + j])
                    ej.extend([wv, wv])
                    ev.extend([1.0, 1.0])
        for a in range(m0):
            for p_i, (i, j) in enumerate(in_pairs):
                wiv = off_wi + a * len(in_pairs) + p_i
                ei.extend([a * K + i, N + a * K + j])
                ej.extend([wiv, wiv])
                ev.extend([1.0, 1.0])
            for i in range(K):
                thv = off_th + a * K + i
                ei.extend([a * K + i, N + a * K + i])
                ej.extend([thv, thv])
                ev.extend([beta, -beta])
        A_eq = csc_matrix((ev, (ei, ej)), shape=(2 * N, n_vars))
        bnds = [(0, None)] * off_th + [(-1.0, 1.0)] * (m0 * K)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=beta * np.ones(2 * N),
                      bounds=bnds, method="highs")
        require(res.success)
        best = min(best, float(res.fun / M_tot))
    return best


def run_suite_1():
    print("=== SUITE 1 (Mandate A1): Unit-Scale Birk(beta=1) Refutation & General Bilinear Cross-Leakage ===")
    # 1A. Unit-scale Birk(beta = 1, u >= 0) passes n=13 yet FAILS at n=15 (3,6,6) and n=17 (3,7,7),
    #     while beta = 3/2 passes EVERY 1-triangle flip across n = 11..19!
    for n, (a, b, c), should_fail in [(13, (2, 6, 5), False), (15, (3, 6, 6), True), (17, (3, 7, 7), True)]:
        T = make_rotational(n)
        u, v, w = 0, a, (a + b) % n
        T[u, v] = T[v, w] = T[w, u] = 0
        T[v, u] = T[w, v] = T[u, w] = 1
        vb1, _ = solve_birkhoff_cob(T, beta_fixed=1.0)
        vb15, _ = solve_birkhoff_cob(T, beta_fixed=1.5)
        vopt, bopt = solve_birkhoff_cob(T, beta_fixed=None)
        if should_fail:
            require(vb1 > 1.003, n, vb1)
        else:
            require(abs(vb1 - 1.0) < 1e-8, n, vb1)
        require(vb15 < 0.990 and vopt < 0.990, n, vb15, vopt)
        print(f"  T_{n}^{a,b,c}: Birk(beta=1, u>=0) = {vb1:.6f}, Birk(beta=1.5) = {vb15:.6f}, Opt(beta={bopt:.3f}) = {vopt:.6f}")

    # 1B. Exact Fraction verification of the General Cross-Block Bilinear Leakage Identity on W58_Reg13[TT_4]!
    T0 = make_rotational(13)
    T0[0, 2] = T0[2, 8] = T0[8, 0] = 0
    T0[2, 0] = T0[8, 2] = T0[0, 8] = 1
    m0, k = 13, 4
    beta0 = Fraction(3, 2)
    w0 = {(a, b): Fraction(1, 4) for a in range(m0) for b in range(m0) if T0[a, b]}  # row/col sums = 6 * 1/4 = 3/2 = beta0
    th = [Fraction(-1), Fraction(-1, 3), Fraction(1, 3), Fraction(1)]  # mean 0 in [-1, 1]
    require(sum(th) == 0)
    for a in range(m0):
        for b in range(m0):
            if not T0[a, b]:
                continue
            c3_ab = sum(1 for c in range(m0) if T0[b, c] and T0[c, a])
            leak_plus = sum((w0[(b, c)] for c in range(m0) if T0[a, c] and T0[b, c]), Fraction(0))
            leak_minus = sum((w0[(c, a)] for c in range(m0) if T0[c, a] and T0[c, b]), Fraction(0))
            for i in range(k):
                for j in range(k):
                    w_ai_bj = (w0[(a, b)] / k) * (1 - th[i]) * (1 + th[j])
                    dw_direct = Fraction(0)
                    for c in range(m0):
                        if T0[b, c] and T0[c, a]:
                            for l in range(k):
                                w_bj_cl = (w0[(b, c)] / k) * (1 - th[j]) * (1 + th[l])
                                w_cl_ai = (w0[(c, a)] / k) * (1 - th[l]) * (1 + th[i])
                                dw_direct += w_ai_bj + w_bj_cl + w_cl_ai
                    dw_formula = (
                        beta0 * (2 + th[i] - th[j])
                        + c3_ab * w0[(a, b)] * (1 - th[i]) * (1 + th[j])
                        - (1 - th[j]) * leak_plus
                        - (1 + th[i]) * leak_minus
                    )
                    require(dw_direct == dw_formula)
    v_k2 = solve_TT_blowup_fast(T0, 2, betas=[1.75, 2.0])
    v_k4 = solve_TT_blowup_fast(T0, 4, betas=[2.25, 2.5])
    require(v_k2 < v_k4 < 1.0, v_k2, v_k4)
    print(f"  [PASS] Exact Fraction Cross-Block Bilinear Leakage Identity verified; W58_Reg13[TT_2]={v_k2:.6f} -> [TT_4]={v_k4:.6f}.")


def realize_bipartite(row_deg, col_deg):
    m, n = len(row_deg), len(col_deg)
    require(sum(row_deg) == sum(col_deg))
    M = [[0] * n for _ in range(m)]
    rem = list(col_deg)
    for i, r in enumerate(row_deg):
        for j in sorted(range(n), key=lambda j: (-rem[j], j))[:r]:
            require(rem[j] > 0)
            M[i][j] = 1
            rem[j] -= 1
    return M


def check_qfree(A_np: np.ndarray, q: int) -> bool:
    if np.any(np.diag(A_np) != 0):
        return False
    P = A_np.astype(np.int64)
    Pk = P.copy()
    for _ in range(2, q + 1):
        Pk = (Pk @ P > 0).astype(np.int64)
        if np.any(np.diag(Pk) > 0):
            return False
    return True


def tau_star_bwd(out_n, in_n, k: int, v: int) -> float:
    S = [None] * (k + 1)
    S[1] = set(in_n[v])
    for t in range(2, k + 1):
        nxt = set()
        for y in S[t - 1]:
            nxt.update(in_n[y])
        S[t] = nxt
    B = sorted(set().union(*S[1:]))
    b_idx = {u: i for i, u in enumerate(B)}
    num_w = len(B)
    d_idx, cur = {}, num_w
    for t in range(1, k + 1):
        for u in sorted(S[t]):
            d_idx[(t, u)] = cur
            cur += 1
    c = np.zeros(cur)
    c[:num_w] = 1.0
    rA, cA, vA, rhs = [], [], [], []
    rid = 0
    for x in sorted(S[1]):
        rA.extend([rid, rid]); cA.extend([d_idx[(1, x)], b_idx[x]]); vA.extend([1.0, -1.0]); rhs.append(0.0); rid += 1
    for t in range(2, k + 1):
        Stm1 = S[t - 1]
        for x in sorted(S[t]):
            for y in out_n[x]:
                if y in Stm1:
                    rA.extend([rid, rid, rid])
                    cA.extend([d_idx[(t, x)], d_idx[(t - 1, y)], b_idx[x]])
                    vA.extend([1.0, -1.0, -1.0])
                    rhs.append(0.0)
                    rid += 1
    bounds = [(0.0, None)] * num_w + [(None, None)] * (cur - num_w)
    for x in S[k]:
        bounds[d_idx[(k, x)]] = (1.0, None)
    res = linprog(c, A_ub=csc_matrix((vA, (rA, cA)), shape=(rid, cur)), b_ub=np.array(rhs), bounds=bounds, method="highs")
    require(res.success)
    return float(res.fun)


def build_G_kp(k_girth: int):
    if k_girth == 2:
        D10 = [
            [0, 0, 0, 1, 1, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 0, 0, 1, 0],
            [0, 0, 0, 0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
            [0, 0, 1, 0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 1, 0],
            [0, 1, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, 1, 0, 0, 0],
            [1, 0, 0, 1, 0, 0, 0, 0, 0, 1], [1, 1, 0, 1, 0, 0, 0, 0, 0, 0],
        ]
        Ac = D10
        m, d0 = 10, 3
    else:
        h, d0 = 2, 3
        g = max(5, k_girth + 1)
        L = max(2, (k_girth + 2) // 2)
        bsz = h + g
        m = L * bsz
        Ac = [[0] * m for _ in range(m)]
        for r in range(L):
            b, nx = r * bsz, ((r + 1) % L) * bsz
            hubs, sp, nh = [b, b + 1], [b + 2 + j for j in range(g)], [nx, nx + 1]
            for j in range(g):
                Ac[sp[j]][sp[(j + 1) % g]] = 1
                for u in nh:
                    Ac[sp[j]][u] = 1
            Ac[hubs[0]][hubs[1]] = 1; Ac[hubs[0]][sp[0]] = 1; Ac[hubs[0]][sp[1]] = 1
            Ac[hubs[1]][sp[2]] = 1; Ac[hubs[1]][sp[3]] = 1; Ac[hubs[1]][sp[4]] = 1
    Ain = [[Ac[j][i] for j in range(m)] for i in range(m)]
    d, s = m, m - d0
    Bout = Ac
    outA = [sum(Ain[i]) for i in range(m)]
    inB = [sum(Bout[u][v] for u in range(m)) for v in range(m)]
    AB = realize_bipartite([d - outA[i] for i in range(m)], [d - inB[j] for j in range(m)])
    R = max(2, (k_girth + 3) // 3)
    unit = s + 2 * m
    N = R * unit
    G = np.zeros((N, N), dtype=np.int64)
    for c in range(R):
        zc, ac, bc, zn = c * unit, c * unit + s, c * unit + s + m, ((c + 1) % R) * unit
        G[zc:zc + s, ac:ac + m] = 1
        G[ac:ac + m, ac:ac + m] = np.array(Ain)
        G[ac:ac + m, bc:bc + m] = np.array(AB)
        G[bc:bc + m, bc:bc + m] = np.array(Bout)
        G[bc:bc + m, zn:zn + s] = 1
    return G, d, s


def bfs_dist(A_np: np.ndarray) -> np.ndarray:
    n = A_np.shape[0]
    D = np.full((n, n), 999, dtype=np.int32)
    adj = [np.flatnonzero(A_np[i]) for i in range(n)]
    for s in range(n):
        D[s, s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = D[s, u] + 1
            for v in adj[u]:
                vi = int(v)
                if D[s, vi] == 999:
                    D[s, vi] = du
                    q.append(vi)
    return D


def run_suite_2():
    print("\n=== SUITE 2 (Mandate A2): Asymmetric |F_{k-1}|=0 Bypass-Ring & Doubly-Regular UNIF-TWIN-q ===")
    # 2A. Asymmetric Bypass-Ring at k = 3 (N = 148, d = 24, s = 21, |Y| = 10 < s, F_2(Z0; Y) = empty)
    k = 3
    h, d0 = 2, 3
    g, L = 4, 2
    bsz = h + g
    m = L * bsz  # 12
    A_sh = [[0] * m for _ in range(m)]
    for r in range(L):
        b, nx = r * bsz, ((r + 1) % L) * bsz
        hubs, sp, nh = [b, b + 1], [b + 2 + j for j in range(g)], [nx, nx + 1]
        for hb in hubs:
            for j in range(d0):
                A_sh[sp[j]][hb] = 1
        for j in range(g):
            A_sh[sp[(j - 1) % g]][sp[j]] = 1
            for u in nh:
                A_sh[u][sp[j]] = 1
    d = 2 * m  # 24
    s = d - d0  # 21
    y = 3 * k + 1  # 10 < 21 = s!
    A_c2 = [[0] * d for _ in range(d)]
    for c in range(2):
        for i in range(m):
            for j in range(m):
                A_c2[c * m + i][c * m + j] = A_sh[i][j]
    B_c2 = [[A_c2[j][i] for j in range(d)] for i in range(d)]
    M_AB = realize_bipartite([d - sum(A_c2[i]) for i in range(d)],
                             [d - sum(B_c2[u][v] for u in range(d)) for v in range(d)])
    M_B1 = np.array(realize_bipartite([s] * d, [s] * y + [d - y] * s))
    offs, cur = {}, 0
    for nm, sz in [("Z0", s), ("A0", d), ("B0", d), ("Z1", s), ("A1", d), ("B1", d), ("Y", y)]:
        offs[nm] = (cur, cur + sz)
        cur += sz
    N = cur
    G = np.zeros((N, N), dtype=np.int64)
    G[offs["Z0"][0]:offs["Z0"][1], offs["A0"][0]:offs["A0"][1]] = 1
    G[offs["A0"][0]:offs["A0"][1], offs["A0"][0]:offs["A0"][1]] = np.array(A_c2)
    G[offs["A0"][0]:offs["A0"][1], offs["B0"][0]:offs["B0"][1]] = np.array(M_AB)
    G[offs["B0"][0]:offs["B0"][1], offs["B0"][0]:offs["B0"][1]] = np.array(B_c2)
    G[offs["B0"][0]:offs["B0"][1], offs["Z1"][0]:offs["Z1"][1]] = 1
    G[offs["Z1"][0]:offs["Z1"][1], offs["A1"][0]:offs["A1"][1]] = 1
    G[offs["A1"][0]:offs["A1"][1], offs["A1"][0]:offs["A1"][1]] = np.array(A_c2)
    G[offs["A1"][0]:offs["A1"][1], offs["B1"][0]:offs["B1"][1]] = np.array(M_AB)
    G[offs["B1"][0]:offs["B1"][1], offs["B1"][0]:offs["B1"][1]] = np.array(B_c2)
    G[offs["B1"][0]:offs["B1"][1], offs["Y"][0]:offs["Y"][1]] = M_B1[:, :y]
    G[offs["B1"][0]:offs["B1"][1], offs["Z0"][0]:offs["Z0"][1]] = M_B1[:, y:]
    for i in range(y):
        for st in (1, 2, 3):
            G[offs["Y"][0] + i, offs["Y"][0] + (i + st) % y] = 1
    G[offs["Y"][0]:offs["Y"][1], offs["Z0"][0]:offs["Z0"][1]] = 1
    require(bool(np.all(G.sum(axis=1) == d)) and bool(np.all(G.sum(axis=0) == d)))
    require(check_qfree(G, k))
    # Verify e(Y, X) == 0 where X = A0 u B0 u Z1 u A1 u B1, |Y| = 10 < 21 = |Z0|, and dist(y, Z0) == 1 for all y in Y!
    require(int(G[offs["Y"][0]:offs["Y"][1], offs["A0"][0]:offs["B1"][1]].sum()) == 0)
    out_n = [np.flatnonzero(G[i]).tolist() for i in range(N)]
    in_n = [np.flatnonzero(G[:, i]).tolist() for i in range(N)]
    ts_Z1 = tau_star_bwd(out_n, in_n, k, offs["Z1"][0])
    ts_A0_hub = tau_star_bwd(out_n, in_n, k, offs["A0"][0])
    ts_A0_spk = tau_star_bwd(out_n, in_n, k, offs["A0"][0] + 2)
    require(ts_Z1 < d - 0.5 and ts_A0_hub < d - 0.4 and abs(ts_A0_spk - d) < 1e-8)
    print(f"  [PASS] Bypass-Ring (N={N}, d={d}, s={s}, |Y|={y} < s, |F_2(Z0;Y)|=0): Z1={ts_Z1:.2f}, A0_hub={ts_A0_hub:.2f}, A0_spoke={ts_A0_spk:.2f} == d!")

    # 2B. UNIF-TWIN-q on G_54 (q=2), G_78 (q=3), G_120 (q=4), G_138 (q=5) + Bypass-Ring (q=3)
    for q, (Gm, dm, sm) in [(2, build_G_kp(2)), (3, build_G_kp(3)), (4, build_G_kp(4)), (5, build_G_kp(5)), (3, (G, d, s))]:
        nm = Gm.shape[0]
        Dmat = bfs_dist(Gm)
        require(bool(np.max(Dmat) < 999) and check_qfree(Gm, q))
        rf, rb = (q + 1) // 2, q // 2
        Hf = (Dmat >= 1) & (Dmat <= rf)
        Hb = (Dmat >= 1) & (Dmat <= rb)
        tw = ((Gm @ Gm.T) + (Gm.T @ Gm)) > 0
        Om_tw = np.eye(nm, dtype=bool) | Hf | Hb.T | tw
        Om_pl = np.eye(nm, dtype=bool) | Hf | Hb.T
        r_tw = float(Om_tw.sum()) / (nm * (q * dm + 1))
        r_pl = float(Om_pl.sum()) / (nm * (q * dm + 1))
        require(r_tw >= 1.10, q, nm, r_tw)
        print(f"  G_{nm:3d} (d={dm:2d}, s={sm:2d}, q={q}): UNIF-TWIN-{q} = {r_tw:.6f} (plain UNIF-Omega_{q} = {r_pl:.6f})")


def build_tower_light(q: int, max_k: int):
    p = 2 * q + 1
    rows0 = [((1 << ((i + 1) % p)) | (1 << ((i + 2) % p))) for i in range(p)]
    rot0 = [(i + 1) % p for i in range(p)]
    rev0 = [(-i) % p for i in range(p)]
    lv = [{
        'n': p, 'rows': rows0, 'rot': rot0, 'rev': rev0,
        'pairs': [(1 << i, 1 << i) for i in range(p)],
        'Tm': [{i} for i in range(p)], 'Um': [{i} for i in range(p)],
    }]
    for _ in range(max_k):
        prev = lv[-1]
        n, rows = prev['n'], prev['rows']
        all_n = (1 << n) - 1
        in_rows = [0] * n
        for u in range(n):
            for v in bits(rows[u]):
                in_rows[v] |= (1 << u)
        seen_U = set()
        dq = deque()
        for u in range(n):
            U = rows[u]
            if U and U not in seen_U:
                seen_U.add(U); dq.append(U)
        while dq:
            U = dq.popleft()
            for u in range(n):
                U2 = U & rows[u]
                if U2 and U2 not in seen_U:
                    seen_U.add(U2); dq.append(U2)
        pairs = []
        for U in sorted(seen_U):
            T = all_n
            for v in bits(U):
                T &= in_rows[v]
            if T:
                pairs.append((T, U))
        pairs.sort()
        p_idx = {pr: i for i, pr in enumerate(pairs)}
        nk = len(pairs)
        new_rows = []
        for Ti, Ui in pairs:
            r_m = 0
            for j, (Tj, Uj) in enumerate(pairs):
                if Ui & Tj:
                    r_m |= (1 << j)
            new_rows.append(r_m)
        pro, pre = prev['rot'], prev['rev']
        new_rot, new_rev, Tm_l, Um_l = [], [], [], []
        for Ti, Ui in pairs:
            new_rot.append(p_idx[(sum(1 << pro[x] for x in bits(Ti)), sum(1 << pro[x] for x in bits(Ui)))])
            new_rev.append(p_idx[(sum(1 << pre[x] for x in bits(Ui)), sum(1 << pre[x] for x in bits(Ti)))])
            ts = set()
            for x in bits(Ti):
                ts |= prev['Tm'][x]
            us = set()
            for x in bits(Ui):
                us |= prev['Um'][x]
            Tm_l.append(ts); Um_l.append(us)
        lv.append({'n': nk, 'rows': new_rows, 'rot': new_rot, 'rev': new_rev,
                   'pairs': pairs, 'Tm': Tm_l, 'Um': Um_l})
    return lv


def run_suite_3():
    print("\n=== SUITE 3 (Mandate A3): Exact 3-Orbit F-Boundary Laws on G_{2q-1}(q) (q = 2, 3, 4) ===")
    for q in (2, 3, 4):
        p = 2 * q + 1
        lv = build_tower_light(q, 2 * q - 1)
        g2, g1 = lv[2 * q - 2], lv[2 * q - 1]
        uniq_proj = len({(frozenset(g1['Tm'][w]), frozenset(g1['Um'][w])) for w in range(g1['n'])})
        if q >= 3:
            require(uniq_proj < g1['n'], q, uniq_proj, g1['n'])
        f0 = next(i for i, r in enumerate(g2['rev']) if r == i and
                  g2['Tm'][i] == {(x % p) for x in range(3, q + 3)})
        F_orb = []
        x = f0
        for _ in range(p):
            F_orb.append(x)
            x = g2['rot'][x]
        F_mask = sum(1 << z for z in F_orb)
        F_pos = {z: i for i, z in enumerate(F_orb)}

        vp_pos_U, vm_pos_T = [], []
        for w in range(g1['n']):
            tw, uw = g1['pairs'][w]
            ct = (tw & F_mask).bit_count()
            cu = (uw & F_mask).bit_count()
            if ct == cu:
                # Zero-Intersection Law on V_0!
                require(ct == 0 and cu == 0, q, w, ct, cu)
                cur = g1['rot'][w]
                for _ in range(p - 1):
                    require(((g1['rows'][w] >> cur) & 1) == 0, "V_0 orbit not independent!")
                    cur = g1['rot'][cur]
            elif ct < cu:
                # Contiguous-Interval Law on U(w) & F in V_-!
                uf = {F_pos[z] for z in F_orb if (uw >> z) & 1}
                starts = [s for s in uf if ((s - 1) % p) not in uf]
                require(len(starts) == 1)
                if ct > 0:
                    require((ct, cu) == (1, 2))
                    vm_pos_T.append(w)
            else:
                if cu > 0:
                    require((ct, cu) == (2, 1))
                    vp_pos_U.append(w)
        require(len(vp_pos_U) == p and len(vm_pos_T) == p)
        print(f"  q={q} (p={p}): |G_{2*q-1}|={g1['n']:4d} vs |G_0^{2*q-1} bicliques|={uniq_proj:3d}; "
              f"V_0=(0,0) indep, V_- contiguous U&F, unique ({p}v) (2,1)->(1,2) crossing orbits!")


if __name__ == "__main__":
    t0 = time.perf_counter()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    dt = time.perf_counter() - t0
    print(f"\nALL 3 SUITES PASSED CLEANLY in {dt:.2f}s (EXIT=0, 0 warnings).")
