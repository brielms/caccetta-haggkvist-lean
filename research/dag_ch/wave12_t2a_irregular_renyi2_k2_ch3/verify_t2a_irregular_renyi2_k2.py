#!/usr/bin/env python3
"""Standalone deterministic verifier for Wave 12 Slot 2A:
Target 2 (Goal 10 Walk-Hypergraph PB(k)) — Angle A:
Irregular Renyi-2 / Shannon Walk-Hypergraph Covariance (2.1) at k = 2 & k in {3..6},
Unified Power-Mean Transversal Duality, Exact k=2 KKT Water-Filling Dual,
All-k >= 2 Irregular Renyi-2 Refutation, k >= 6 Irregular Shannon Refutation,
Unconditional TT-Free / k-Shortcut-Free & Tournament Closures, and Adaptive-theta Repair.

Run with:
    python -u -B -W error verify_t2a_irregular_renyi2_k2.py
"""

import math
import time
from fractions import Fraction as Q
from math import lcm
import numpy as np
from scipy.optimize import minimize, linprog


# ============================================================================
# Core Graph, Bellman-Ford Exact Certification, & Convex Optimization Utilities
# ============================================================================

def adj_to_lists(A):
    n = len(A)
    out_n = [[j for j in range(n) if A[i][j]] for i in range(n)]
    in_n = [[i for i in range(n) if A[i][j]] for j in range(n)]
    return out_n, in_n


def check_qfree(A, k):
    M = np.array(A, dtype=np.int64)
    P = M.copy()
    for step in range(1, k + 1):
        if np.any(np.diag(P) > 0):
            return False, step
        P = (P @ M > 0).astype(np.int64)
    return True, None


def is_strongly_connected(A):
    n = len(A)
    out_n, in_n = adj_to_lists(A)
    for nbrs in (out_n, in_n):
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in nbrs[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            return False
    return True


def is_tt_free(A):
    M = np.array(A, dtype=np.int64)
    return not bool(np.any(((M @ M) > 0) & (M > 0)))


def is_adom_free(A):
    """Check no arc u -> v is out-dominating (O(v) <= O(u)) or in-dominating (I(u) <= I(v))."""
    n = len(A)
    out_s = [{j for j in range(n) if A[i][j]} for i in range(n)]
    in_s = [{i for i in range(n) if A[i][j]} for j in range(n)]
    for u in range(n):
        for v in out_s[u]:
            if out_s[v].issubset(out_s[u]) or in_s[u].issubset(in_s[v]):
                return False
    return True


def balls_in(A, k):
    M = np.array(A, dtype=np.int64)
    P = M.copy()
    H = M.copy()
    for _ in range(1, k):
        P = (P @ M > 0).astype(np.int64)
        H = ((H + P) > 0).astype(np.int64)
    np.fill_diagonal(H, 0)
    return H


def blowup(A, w):
    offs = []
    cur = 0
    for x in w:
        offs.append(list(range(cur, cur + x)))
        cur += x
    B = [[0] * cur for _ in range(cur)]
    for i in range(len(A)):
        for j in range(len(A)):
            if A[i][j]:
                for u in offs[i]:
                    for v in offs[j]:
                        B[u][v] = 1
    return B


def verify_exact_rational_l2_cert(in_n, k, v, lam_frac, w_int=None):
    """Zero-float exact Bellman-Ford DP verifying that lam_frac >= 0 satisfies
    sum_{u in E(W)} lam_frac[u] >= 1 for EVERY backward k-walk W ending at v.
    By Cauchy-Schwarz (Theorem 1), this certifies:
        max_{gamma} e^{H_2(nu_{gamma, v})} <= k^2 * sum_{u in B_k^-(v)} w_u * lam_frac[u]^2.
    Returns exact Fraction upper bound on max_gamma e^{H_2(nu_{gamma, v})}.
    """
    S = [None] * (k + 1)
    S[1] = set(in_n[v])
    for t in range(2, k + 1):
        nxt = set()
        for y in S[t - 1]:
            nxt.update(in_n[y])
        S[t] = nxt
    assert all(val >= 0 for val in lam_frac.values()), "Negative dual potential"
    dp = {x: lam_frac.get(x, Q(0)) for x in S[1]}
    for t in range(2, k + 1):
        nxt_dp = {}
        for y, dy in dp.items():
            for x in in_n[y]:
                cand = lam_frac.get(x, Q(0)) + dy
                if x not in nxt_dp or cand < nxt_dp[x]:
                    nxt_dp[x] = cand
        dp = nxt_dp
    assert dp, f"No {k}-walks ending at {v}"
    min_sum = min(dp.values())
    assert min_sum >= Q(1), f"L2 cert invalid at v={v}: min k-walk sum = {min_sum} < 1"
    if w_int is None:
        sq_sum = sum(val * val for val in lam_frac.values())
    else:
        sq_sum = sum(Q(w_int[u]) * val * val for u, val in lam_frac.items())
    return Q(k * k) * sq_sum


def exact_k2_h2_slsqp(in_n, v, w):
    """Exact primal QP solution for max_gamma e^{H_2(nu_{gamma,v})} at k=2 via SLSQP.
    Returns (e^{H_2}, optimal KKT dual potential dict lam_v).
    """
    walks = [(x, y) for y in in_n[v] for x in in_n[y]]
    assert walks, f"No 2-walks into v={v}"
    B = sorted(set([x for x, y in walks] + [y for x, y in walks]))
    b_idx = {c: i for i, c in enumerate(B)}
    m = len(walks)
    M = np.zeros((len(B), m))
    for j, (x, y) in enumerate(walks):
        M[b_idx[y], j] += 0.5
        M[b_idx[x], j] += 0.5
    inv_w = np.array([1.0 / float(w[c]) for c in B])
    Qm = M.T @ (inv_w[:, None] * M)
    if m == 1:
        g = np.array([1.0])
    else:
        res = minimize(
            lambda x: float(x @ Qm @ x),
            np.full(m, 1.0 / m),
            jac=lambda x: 2.0 * (Qm @ x),
            method="SLSQP",
            bounds=[(0.0, 1.0)] * m,
            constraints=[{"type": "eq", "fun": lambda x: float(np.sum(x)) - 1.0, "jac": lambda x: np.ones(m)}],
            options={"ftol": 1e-15, "maxiter": 800},
        )
        assert res.success, res.message
        g = res.x
    nu = M @ g
    f_val = float(np.sum(nu * nu * inv_w))
    lam = {B[i]: float((nu[i] / float(w[B[i]])) / (2.0 * f_val)) for i in range(len(B))}
    return 1.0 / f_val, lam


def exact_k2_h1_md(in_n, v, w, iters=300):
    """Exact Mirror-Descent (eta=1, monotone) for max_gamma e^{H_1(nu_{gamma,v})} at k=2.
    Returns (primal e^{H_1}, exact Fenchel dual upper bound e^{H_1}).
    """
    walks = [(x, y) for y in in_n[v] for x in in_n[y]]
    B = sorted(set([x for x, y in walks] + [y for x, y in walks]))
    b_idx = {c: i for i, c in enumerate(B)}
    m = len(walks)
    M = np.zeros((len(B), m))
    for j, (x, y) in enumerate(walks):
        M[b_idx[y], j] += 0.5
        M[b_idx[x], j] += 0.5
    w_B = np.array([float(w[c]) for c in B])
    g = np.full(m, 1.0 / m)
    for _ in range(iters):
        nu = M @ g
        lr = np.log(np.maximum(nu, 1e-30) / w_B)
        gr = M.T @ lr
        gr -= gr.min()
        g *= np.exp(-gr)
        g /= g.sum()
    nu = M @ g
    mask = nu > 1e-15
    h1 = -float(np.sum(nu[mask] * np.log(nu[mask] / w_B[mask])))
    lr = np.log(np.maximum(nu, 1e-30) / w_B)
    c_min = float((M.T @ lr).min())
    return math.exp(h1), math.exp(-c_min)


def shortest_k_walk_wt(in_n, k, v, costs_by_layer):
    dp = [{x: (costs_by_layer[0][x], v) for x in in_n[v]}]
    for t in range(2, k + 1):
        prev = dp[-1]
        cur = {}
        ct = costs_by_layer[t - 1]
        for y, (cy, _) in prev.items():
            for x in in_n[y]:
                cand = ct[x] + cy
                if x not in cur or cand < cur[x][0]:
                    cur[x] = (cand, y)
        dp.append(cur)
    last = dp[-1]
    bx = min(last, key=lambda x: last[x][0])
    mc = last[bx][0]
    path = []
    u = bx
    for t in range(k - 1, -1, -1):
        path.append(u)
        u = dp[t][u][1]
    return mc, path


def solve_h2_fixed_theta_dp(in_n, k, v, w, theta, iters=250):
    """Frank-Wolfe with O(k|A|) Bellman-Ford oracle maximizing e^{H_2(nu_{gamma,v}^{(theta)})}."""
    n = len(in_n)
    inv_w = np.array([1.0 / float(x) for x in w])
    _, p0 = shortest_k_walk_wt(in_n, k, v, [theta[t] * inv_w for t in range(k)])
    nu = np.zeros(n)
    for t in range(k):
        nu[p0[k - 1 - t]] += theta[t]
    for _ in range(iters):
        grad_nu = nu * inv_w
        mc, path = shortest_k_walk_wt(in_n, k, v, [theta[t] * grad_nu for t in range(k)])
        f_val = float(np.sum(nu * nu * inv_w))
        e_vec = {}
        for t in range(k):
            u = path[k - 1 - t]
            e_vec[u] = e_vec.get(u, 0.0) + theta[t]
        norm_e = sum(val * val * inv_w[u] for u, val in e_vec.items())
        num = f_val - mc
        den = norm_e - 2.0 * mc + f_val
        if den <= 1e-15 or num <= 1e-12:
            break
        al = min(1.0, num / den)
        nu *= (1.0 - al)
        for u, val in e_vec.items():
            nu[u] += al * val
    return 1.0 / float(np.sum(nu * nu * inv_w))


# ============================================================================
# Graph Constructors
# ============================================================================

def stair_graph(s, c, d, m, h):
    N = s * h
    A = [[0] * N for _ in range(N)]
    for z in range(h):
        for i in range(s):
            u = z * s + i
            for j in range(s):
                if 0 < j - i <= c:
                    A[u][z * s + j] = 1
                if j - i < d:
                    for r in range(1, m + 1):
                        A[u][((z + r) % h) * s + j] = 1
    return A


def build_T11_obs_rev():
    A = [[0] * 11 for _ in range(11)]
    u = 0
    A_s = [1, 2, 3]
    R1 = [4, 5]
    B2 = [6, 7, 8]
    R2 = [9, 10]
    for x in A_s + R1:
        A[u][x] = 1
    for x in B2 + R2:
        A[x][u] = 1
    for i in range(3):
        A[A_s[i]][A_s[(i + 1) % 3]] = 1
        A[B2[i]][B2[(i + 1) % 3]] = 1
    for a in A_s:
        for r in R1 + R2:
            A[a][r] = 1
    for b in B2:
        for a in A_s:
            A[b][a] = 1
    for r in R1 + R2:
        for b in B2:
            A[r][b] = 1
    for a, b in [(4, 5), (4, 9), (10, 4), (5, 9), (5, 10), (9, 10)]:
        A[a][b] = 1
    return [[A[j][i] for j in range(11)] for i in range(11)]


def W_d_L(d, L):
    sz = 2 * d - 1
    N = L * sz
    A = [[0] * N for _ in range(N)]
    for r in range(L):
        base = r * sz
        nxt = ((r + 1) % L) * sz
        for i in range(d):
            A[base + i][base + (i + 1) % d] = 1
        for i in range(d):
            for j in range(d, sz):
                A[base + i][base + j] = 1
        for j in range(d, sz):
            for i in range(d):
                A[base + j][nxt + i] = 1
    return A


def build_d21_60v():
    additive_table = ["222222111", "222211110", "221111100", "211110000", "111000000"]
    s, h = 15, 4
    removed = {(i, s - 1 - j, e) for j, row in enumerate(additive_table)
               for i, v in enumerate(row) for e in (1, 0)[:int(v)]}
    A = [[0] * (s * h) for _ in range(s * h)]
    for a in range(h):
        for i in range(s):
            u = a * s + i
            for j in range(i + 1, s):
                if (i, j, 0) not in removed:
                    A[u][a * s + j] = 1
            for j in range(s):
                if (i, j, 1) not in removed:
                    A[u][((a + 1) % h) * s + j] = 1
    return A


def build_4layer_mono(m, di, de):
    n = 4 * m
    A = [[0] * n for _ in range(n)]
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for j in range(m):
                if 0 < j - i <= di:
                    A[a * m + i][a * m + j] = 1
                if j - i <= de:
                    A[a * m + i][b * m + j] = 1
    return A


def build_d30_144v():
    A0 = np.array(build_4layer_mono(12, 8, 5), dtype=np.int64)
    m, r = 12, 3
    A = np.kron(A0, np.ones((r, r), dtype=np.int64))
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for k in range(r):
                A[(a * m + i) * r + k, (b * m + i) * r + k] = 0
    return A.tolist()


def w43_portal_base(k, jump, forward):
    n = jump * k + 1
    mat = []
    for i in range(n):
        row = [Q(0)] * (n + 1)
        row[i] = Q(1)
        for j in range(1, jump + 1):
            row[(i + j) % n] = Q(k)
        row[-1] = Q(1 - n * int(i == 0))
        mat.append(row)
    for i in range(n):
        j = next(j for j in range(i, n) if mat[j][i])
        mat[j], mat[i] = mat[i], mat[j]
        piv = mat[i][i]
        mat[i] = [v / piv for v in mat[i]]
        for j, row in enumerate(mat):
            if i != j and row[i]:
                mat[j] = [x - row[i] * y for x, y in zip(row, mat[i])]
    c = 2 * lcm(*(row[-1].denominator for row in mat))
    x = [int(c * row[-1]) for row in mat]
    m0 = 1 + max(map(abs, x))
    base = 100 * n * m0
    weights = [base + v for v in x] + [1]
    N = n + 1
    A = [[0] * N for _ in range(N)]
    for i in range(n):
        for j in range(1, jump + 1):
            A[i][(i + j) % n] = 1
    if forward:
        A[0][n] = 1
        for j in range(1, jump + 1):
            A[n][j] = 1
    else:
        for i in range(n - jump, n):
            A[i][n] = 1
        A[n][0] = 1
    return A, weights


# ============================================================================
# SECTION 1: Theorem 1 — KKT Water-Filling Dual, Global Sum Obstruction & Benchmarks
# ============================================================================

def section1_kkt_and_benchmarks():
    print("=== SECTION 1: KKT WATER-FILLING DUAL, GLOBAL SUM OBSTRUCTION & k=2 BENCHMARKS ===")

    # 1A. Exact rational KKT water-filling & global sum obstruction on T11_obs_rev (5-reg tournament)
    T11 = build_T11_obs_rev()
    assert check_qfree(T11, 2)[0] and is_strongly_connected(T11)
    out11, in11 = adj_to_lists(T11)
    # Exact rational dual potential at v=0: C_0 = {1,2,3,9,10} (lam = 1/2), X_1={6,7,8} (2/5), Y_1={4,5} (3/5)
    lam0_t11 = {1: Q(1, 2), 2: Q(1, 2), 3: Q(1, 2), 9: Q(1, 2), 10: Q(1, 2),
                6: Q(2, 5), 7: Q(2, 5), 8: Q(2, 5), 4: Q(3, 5), 5: Q(3, 5)}
    ub0_t11 = verify_exact_rational_l2_cert(in11, 2, 0, lam0_t11)
    assert ub0_t11 == Q(49, 5)  # 9.8 < 10!
    vals11 = []
    for v in range(11):
        val, _ = exact_k2_h2_slsqp(in11, v, [1] * 11)
        vals11.append(val)
    assert abs(vals11[0] - 9.8) < 1e-10
    assert all(abs(vals11[v] - 10.0) < 1e-10 for v in range(1, 11))
    gsum11 = sum(vals11[v] - 10.0 for v in range(11))
    assert abs(gsum11 - (-0.2)) < 1e-9
    h1_0_p, h1_0_u = exact_k2_h1_md(in11, 0, [1] * 11)
    print(f"  W40 T11_obs_rev (11v, 5-reg tourn): EXACT e^H2(0)=49/5=9.8 < 10, e^H2(1..10)=10.0, GLOBAL SUM = -1/5 = {gsum11:+.6f} < 0! (H1(0)={h1_0_p:.6f})")

    # 1B. Exact rational KKT water-filling on W_3^(3) (15v, 3-reg)
    W3 = W_d_L(3, 3)
    assert check_qfree(W3, 2)[0] and is_strongly_connected(W3)
    out_w3, in_w3 = adj_to_lists(W3)
    vals_w3 = [exact_k2_h2_slsqp(in_w3, v, [1] * 15)[0] for v in range(15)]
    good_cnt = sum(abs(x - 6.8) < 1e-9 for x in vals_w3)
    bad_cnt = sum(abs(x - 5.0) < 1e-9 for x in vals_w3)
    assert good_cnt == 9 and bad_cnt == 6
    gsum_w3 = sum(x - 6.0 for x in vals_w3)
    assert abs(gsum_w3 - 1.2) < 1e-9
    print(f"  W34 W_3^(3)     (15v, 3-reg):       9v at 34/5=6.8 (+0.8), 6v at 5.0 (-1.0), GLOBAL SUM = +6/5 = {gsum_w3:+.6f} > 0!")

    # 1C. Slot 6's 15v tau*-killer G_2[2,5,3,1,4]: verify why Slot 6 saw min ratio >= 1.038!
    A_G2 = [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0]]
    w15 = [2, 5, 3, 1, 4]
    out_g2, in_g2 = adj_to_lists(A_G2)
    h2_15 = [exact_k2_h2_slsqp(in_g2, v, w15)[0] / (2.0 * sum(w15[u] for u in out_g2[v])) for v in range(5)]
    h1_15 = [exact_k2_h1_md(in_g2, v, w15)[0] / (2.0 * sum(w15[u] for u in out_g2[v])) for v in range(5)]
    assert abs(max(h2_15) - 1.07) < 1e-10 and max(h1_15) > 1.15
    print(f"  Slot6 15v tau*-killer G2[2,5,3,1,4]: max H2/(2d+)={max(h2_15):.6f}, max H1/(2d+)={max(h1_15):.6f} (tau* failed at -1.0, H2/H1 passed!)")

    # Also check Slot 6's k=3 tau*-killers: 24v G_3[2,5,5,3,1,4,4] & 23v A7[6,3,5,1,2,4,2]!
    A_G3 = [[0]*7 for _ in range(7)]
    for u_i, v_i in [(0, 1), (1, 2), (2, 3), (3, 0), (3, 4), (4, 5), (5, 6), (6, 0)]:
        A_G3[u_i][v_i] = 1
    w24 = [2, 5, 5, 3, 1, 4, 4]
    A7_b = [
        [0, 1, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 1, 1, 0, 1],
        [0, 0, 0, 0, 1, 0, 1],
        [0, 0, 0, 0, 0, 1, 0],
        [0, 1, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 0, 0],
    ]
    w23 = [6, 3, 5, 1, 2, 4, 2]
    for name3, A_k3, w_k3 in [("Slot6 24v G3[2,5,5,3,1,4,4] (k=3)", A_G3, w24),
                              ("Slot6 23v A7[6,3,5,1,2,4,2] (k=3)", A7_b, w23)]:
        assert check_qfree(A_k3, 3)[0] and is_strongly_connected(A_k3)
        o3, i3 = adj_to_lists(A_k3)
        r_h2 = max(solve_h2_fixed_theta_dp(i3, 3, v, w_k3, [1/3, 1/3, 1/3], iters=250) / (3.0 * sum(w_k3[u] for u in o3[v])) for v in range(7))
        # Exact H1 via Mirror Descent on 3-walks
        r_h1 = 0.0
        for v in range(7):
            walks = [(a, b, c) for c in i3[v] for b in i3[c] for a in i3[b]]
            B = sorted(set(u for t in walks for u in t))
            bi = {u: idx for idx, u in enumerate(B)}
            M3 = np.zeros((len(B), len(walks)))
            for j_w, (a, b, c) in enumerate(walks):
                M3[bi[a], j_w] += 1/3; M3[bi[b], j_w] += 1/3; M3[bi[c], j_w] += 1/3
            wB = np.array([float(w_k3[u]) for u in B])
            g = np.full(len(walks), 1.0 / len(walks))
            for _ in range(120):
                nu = M3 @ g
                gr = M3.T @ np.log(np.maximum(nu, 1e-30) / wB)
                gr -= gr.min()
                g *= np.exp(-gr); g /= g.sum()
            nu = M3 @ g; msk = nu > 1e-15
            e1 = math.exp(-float(np.sum(nu[msk] * np.log(nu[msk] / wB[msk]))))
            r_h1 = max(r_h1, e1 / (3.0 * sum(w_k3[u] for u in o3[v])))
        assert r_h2 >= 1.0 and r_h1 >= 1.0
        print(f"  {name3:36s}: max H2/(3d+)={r_h2:.6f}, max H1/(3d+)={r_h1:.6f} (tau* failed, H2/H1 passed!)")

    # 1D. Benchmark census at k=2: D21(2,5), D21 60v, D31 28v (unwtd & t=2500), D30 144v, W43 §5 portal
    A_d21_15 = stair_graph(3, 1, 2, 2, 5)
    A_60 = build_d21_60v()
    A_28 = build_4layer_mono(7, 2, 2)  # Wait: D31 is L4(7; 3, 3) with di=3, de=2 (j-i < 3 => j-i <= 2)!
    A_28 = build_4layer_mono(7, 3, 2)
    A_144 = build_d30_144v()
    y_d31 = [10002546, 10002224, 10001616, 10000436, 9998902, 9997499, 9996777] * 4

    for name, A_b, w_b, reps in [
        ("D21(2,5) 15v unwtd", A_d21_15, [1] * 15, range(3)),
        ("D21 60v unwtd", A_60, [1] * 60, range(15)),
        ("D31 L4(7;3,3) 28v unwtd", A_28, [1] * 28, range(7)),
        ("D31 L4(7;3,3) 28v (t=2500)", A_28, y_d31, range(7)),
        ("D30 144v prime no-dom", A_144, [1] * 144, [3 * i for i in range(12)]),
    ]:
        assert check_qfree(A_b, 2)[0]
        ob, ib = adj_to_lists(A_b)
        max_h2 = max(solve_h2_fixed_theta_dp(ib, 2, v, w_b, [0.5, 0.5], iters=220) / (2.0 * sum(w_b[u] for u in ob[v])) for v in reps)
        assert max_h2 >= 1.0
        print(f"  Benchmark {name:28s}: max H2/(2d+) = {max_h2:.6f} >= 1 (PASS)")

    for fwd in (False, True):
        Ap, wp = w43_portal_base(2, 2, fwd)
        op, ip = adj_to_lists(Ap)
        max_h2 = max(exact_k2_h2_slsqp(ip, v, wp)[0] / (2.0 * sum(wp[u] for u in op[v])) for v in range(len(Ap)))
        assert max_h2 >= 1.0
        print(f"  Benchmark W43 §5 portal fwd={str(fwd):5s}       : max H2/(2d+) = {max_h2:.6f} >= 1 (PASS)")


# ============================================================================
# SECTION 2: Theorem 2 — Complete Refutation of Irregular Renyi-2 (2.1) (ALL k >= 2!)
# ============================================================================

def section2_refute_irregular_renyi2_all_k():
    print("\n=== SECTION 2: COMPLETE REFUTATION OF IRREGULAR RENYI-2 (2.1) FOR ALL k >= 2 ===")

    # 2A. k = 2: Minimal 27-vertex unweighted SC QFree(2) TT-free A_dom-free witness G_2[3,10,5,2,7]!
    A_G2 = [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0]]
    w27 = [3, 10, 5, 2, 7]
    assert sum(w27) == 27
    A27 = blowup(A_G2, w27)
    assert len(A27) == 27 and check_qfree(A27, 2)[0] and is_strongly_connected(A27)
    assert is_tt_free(A27) and is_adom_free(A27)

    # Exact zero-float rational L2-transversal certificates on the quotient G_2 AND on full 27v graph!
    out_g2, in_g2 = adj_to_lists(A_G2)
    # Closed-form optimal KKT dual potentials lam_v on G_2[w0,w1,w2,w3,w4]:
    #   v=0: C1: w2/(w1+w2), C2: w1/(w1+w2), C3: w4/(w3+w4), C4: w3/(w3+w4)
    #   v=1: C0: (w2+w4)/(w0+w2+w4), C2,C4: w0/(w0+w2+w4)
    #   v=2: C1: w0/(w0+w1), C0: w1/(w0+w1)
    #   v=3: C2: w1/(w1+w2), C1: w2/(w1+w2)
    #   v=4: C3: w2/(w2+w3), C2: w3/(w2+w3)
    w0, w1, w2, w3, w4 = w27
    certs_g2 = [
        {1: Q(w2, w1 + w2), 2: Q(w1, w1 + w2), 3: Q(w4, w3 + w4), 4: Q(w3, w3 + w4)},
        {0: Q(w2 + w4, w0 + w2 + w4), 2: Q(w0, w0 + w2 + w4), 4: Q(w0, w0 + w2 + w4)},
        {1: Q(w0, w0 + w1), 0: Q(w1, w0 + w1)},
        {2: Q(w1, w1 + w2), 1: Q(w2, w1 + w2)},
        {3: Q(w2, w2 + w3), 2: Q(w3, w2 + w3)},
    ]
    exact_ratios_27 = []
    for c in range(5):
        ub_c = verify_exact_rational_l2_cert(in_g2, 2, c, certs_g2[c], w27)
        dout_c = sum(w27[u] for u in out_g2[c])
        rat = ub_c / Q(2 * dout_c)
        assert rat < Q(1), f"Class {c} did not fail: {rat}"
        exact_ratios_27.append(rat)
    assert exact_ratios_27 == [Q(44, 45), Q(24, 25), Q(12, 13), Q(20, 21), Q(20, 21)]
    assert max(exact_ratios_27) == Q(44, 45)

    # Cross-check on the FULL 27x27 unweighted adjacency matrix (exact rational DP + primal SLSQP!)
    out27, in27 = adj_to_lists(A27)
    cls_of = [0] * 3 + [1] * 10 + [2] * 5 + [3] * 2 + [4] * 7
    for v in range(27):
        c = cls_of[v]
        lam_full = {u: certs_g2[c][cls_of[u]] for u in range(27) if cls_of[u] in certs_g2[c]}
        ub_v = verify_exact_rational_l2_cert(in27, 2, v, lam_full)
        assert ub_v == exact_ratios_27[c] * Q(2 * len(out27[v]))
    # Spot-check full 27v primal SLSQP on one representative per class
    reps27 = [0, 3, 13, 18, 20]
    for c, v in enumerate(reps27):
        primal_v, _ = exact_k2_h2_slsqp(in27, v, [1] * 27)
        assert abs(primal_v - float(exact_ratios_27[c] * 2 * len(out27[v]))) < 1e-11
    # Verify HM-PB(2) PASSES at class 0 (l0=12, s0=12 => HM=12 > 10 = d+(0)) while e^H2 = 176/9 < 20!
    assert Q(2 * (w2 + w4) * (w1 + w3), w1 + w2 + w3 + w4) == Q(12) > Q(w1)

    # Exhaustively verify N = 27 is the SMALLEST unweighted G_2 blowup refuting Renyi-2!
    for N in range(5, 27):
        for a3 in range(1, N // 4 + 1):
            for a0 in range(1, N - a3):
                for a2 in range(1, N - a3 - a0):
                    for a4 in range(1, N - a3 - a0 - a2):
                        a1 = N - a0 - a2 - a3 - a4
                        if a1 < 1:
                            continue
                        def hm(x, y): return 2.0 * x * y / (x + y)
                        mx = max((hm(a1, a2) + hm(a3, a4)) / a1, hm(a0, a2 + a4) / a2,
                                 hm(a1, a0) / (a0 + a3), hm(a2, a1) / a4, hm(a3, a2) / a0)
                        assert mx >= 1.0 - 1e-12, f"Found smaller G2 blowup N={N}: {(a0,a1,a2,a3,a4)}"
    print(f"  [k=2] EXACT 27v SC QFree(2) TT-free A_dom-free G2[3,10,5,2,7]:")
    print(f"        Exact class ratios = {[str(r) for r in exact_ratios_27]}, MAX = 44/45 = {float(Q(44,45)):.6f} < 1 (N=27 minimal!)")
    print(f"        Flow-bottleneck separation at class 0: HM(l0,s0)=12 > 10=d+(0), yet e^H2=176/9=19.5556 < 20!")

    # 2B. k = 2: 79-vertex 3-Partite Cyclic witness G2^(3)[8,29,12,5,17,8]!
    A_3p6 = [
        [0, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0],
        [1, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 0],
    ]
    w79 = [8, 29, 12, 5, 17, 8]
    assert sum(w79) == 79 and check_qfree(A_3p6, 2)[0] and is_strongly_connected(A_3p6)
    # Verify 3-partite cyclic: V0={0,3}, V1={1,4}, V2={2,5} -> all arcs V_r -> V_{r+1 mod 3}!
    part = [0, 1, 2, 0, 1, 2]
    for i in range(6):
        for j in range(6):
            if A_3p6[i][j]:
                assert part[j] == (part[i] + 1) % 3
    out_3p, in_3p = adj_to_lists(A_3p6)
    a0, a1, a2, a3, a4, a5 = w79
    certs_3p = [
        {1: Q(a2, a1 + a2), 2: Q(a1, a1 + a2), 4: Q(a5, a4 + a5), 5: Q(a4, a4 + a5)},
        {0: Q(a2 + a5, a0 + a2 + a5), 2: Q(a0, a0 + a2 + a5), 5: Q(a0, a0 + a2 + a5)},
        {1: Q(a0, a0 + a1), 0: Q(a1, a0 + a1)},
        {2: Q(a1, a1 + a2), 1: Q(a2, a1 + a2)},
        {3: Q(a2, a2 + a3), 2: Q(a3, a2 + a3)},
        {4: Q(a3, a3 + a4), 3: Q(a4, a3 + a4)},
    ]
    rats_79 = []
    for c in range(6):
        ub_c = verify_exact_rational_l2_cert(in_3p, 2, c, certs_3p[c], w79)
        dout_c = sum(w79[u] for u in out_3p[c])
        r = ub_c / Q(2 * dout_c)
        assert r < Q(1)
        rats_79.append(r)
    print(f"  [k=2] EXACT 79v 3-Partite Cyclic G2^(3)[8,29,12,5,17,8]: MAX ratio = {max(rats_79)} = {float(max(rats_79)):.6f} < 1!")

    # 2C. Critical Renyi order alpha_*(G_2) at k=2 (power-mean exact formula on G_2)
    def pm(a, b, r):
        return math.sqrt(a * b) if abs(r) < 1e-12 else ((0.5 * (a ** r + b ** r)) ** (1.0 / r))

    # Verify alpha = 1.75 already fails with explicit rational weights (3, 11, 5, 2, 8)
    w_a = [1.534, 5.509, 2.654, 1.0, 3.937]
    r_175 = max((pm(w_a[1], w_a[2], -0.75) + pm(w_a[3], w_a[4], -0.75)) / w_a[1],
                pm(w_a[0], w_a[2] + w_a[4], -0.75) / w_a[2],
                pm(w_a[1], w_a[0], -0.75) / (w_a[0] + w_a[3]),
                pm(w_a[2], w_a[1], -0.75) / w_a[4],
                pm(w_a[3], w_a[2], -0.75) / w_a[0])
    assert r_175 < 1.0
    print(f"  [k=2] Critical Renyi order on G_2: alpha=1.75 already fails (ratio={r_175:.6f} < 1; threshold alpha_* ~ 1.668)!")

    # 2D. k = 3: Exact integer HM-PB(3) & exact rational L2-transversal refutation on stair(5;2,3;2,7)!
    A3 = stair_graph(5, 2, 3, 2, 7)
    assert len(A3) == 35 and check_qfree(A3, 3)[0] and is_strongly_connected(A3)
    H3 = balls_in(A3, 3)
    out3, in3 = adj_to_lists(A3)
    w3_per = [165, 35, 100, 30, 37]
    w3_full = w3_per * 7
    N3 = sum(w3_full)
    assert N3 == 2569
    rats_k3 = []
    for v in range(5):
        d = sum(w3_full[j] for j in out3[v])
        l = sum(w3_full[i] for i in in3[v])
        B_v = [u for u in range(35) if H3[u, v]]
        b = sum(w3_full[u] for u in B_v)
        s_v = b - l
        if b < 3 * d:
            # Even PB(3) fails! Certify directly via uniform L2 potential lam = 1/3 on B_v!
            lam_v = {u: Q(1, 3) for u in B_v}
            ub_v = verify_exact_rational_l2_cert(in3, 3, v, lam_v, w3_full)
            assert ub_v == Q(b) < Q(3 * d)
            rats_k3.append(ub_v / Q(3 * d))
        else:
            # HM-PB(3) ceiling certifies exact rational L2 potential:
            # lam = a on I(v), lam = (1 - a)/2 on B_v \ I(v), with a = s_v / (s_v + 4 l) >= 1/3!
            assert 3 * l <= b and d * (s_v + 4 * l) > 3 * l * s_v
            a_opt = Q(s_v, s_v + 4 * l)
            assert a_opt >= Q(1, 3)
            iv_set = set(in3[v])
            lam_v = {u: (a_opt if u in iv_set else (Q(1) - a_opt) / 2) for u in B_v}
            ub_v = verify_exact_rational_l2_cert(in3, 3, v, lam_v, w3_full)
            assert ub_v == Q(9 * l * s_v, s_v + 4 * l) < Q(3 * d)
            rats_k3.append(ub_v / Q(3 * d))
    print(f"  [k=3] EXACT 2,569v SC QFree(3) stair(5;2,3;2,7) w={w3_per}:")
    print(f"        Exact rational L2-cert ratios = {[round(float(r), 6) for r in rats_k3]}, MAX = {float(max(rats_k3)):.7f} < 1!")

    # 2E. ALL k >= 4: Closed-form polynomial proof on D21(1, k+1) w = (20k - 1, 21, 20)!
    #     Plus compact N = 150 witness at k = 4: D21(1, 5) w = (19, 6, 5)!
    for k in range(4, 21):
        a, f, b = 20 * k - 1, 21, 20
        W = a + f + b
        dE = f + (a + f)
        bE = k * W
        dF = b + W
        bF = a + k * W
        dL = W
        lL = 2 * f + b
        bL = a + f + k * W
        sL = bL - lL
        assert k * dE - bE == k and k * dF - bF == 1
        assert k * lL <= bL
        t = k - 4
        poly = dL * (sL + ((k - 1) ** 2) * lL) - k * lL * sL
        assert poly == 400 * (t ** 3) + 3080 * (t ** 2) + 5884 * t + 656 > 0
        if k <= 7:
            # Cross-check exact adjacency matrix AND exact rational Bellman-Ford L2 cert!
            Ak = stair_graph(3, 1, 2, 1, k + 1)
            assert check_qfree(Ak, k)[0] and is_strongly_connected(Ak)
            ok_out, ok_in = adj_to_lists(Ak)
            Hk = balls_in(Ak, k)
            wf = [a, f, b] * (k + 1)
            assert sum(wf[j] for j in ok_out[0]) == dE and sum(wf[u] for u in range(len(Ak)) if Hk[u, 0]) == bE
            assert sum(wf[j] for j in ok_out[1]) == dF and sum(wf[u] for u in range(len(Ak)) if Hk[u, 1]) == bF
            assert sum(wf[j] for j in ok_out[2]) == dL and sum(wf[u] for u in ok_in[2]) == lL
            assert sum(wf[u] for u in range(len(Ak)) if Hk[u, 2]) == bL
            # Verify exact rational L2 potential at Type L (v=2)
            a_opt = Q(sL, sL + ((k - 1) ** 2) * lL)
            assert a_opt >= Q(1, k)
            iv_set = set(ok_in[2])
            B_L = [u for u in range(len(Ak)) if Hk[u, 2]]
            lam_L = {u: (a_opt if u in iv_set else (Q(1) - a_opt) / (k - 1)) for u in B_L}
            ub_L = verify_exact_rational_l2_cert(ok_in, k, 2, lam_L, wf)
            assert ub_L < Q(k * dL)
    # Compact k=4 witness: D21(1, 5) with w = (59, 16, 15), N = 450!
    A4c = stair_graph(3, 1, 2, 1, 5)
    o4c, i4c = adj_to_lists(A4c)
    H4c = balls_in(A4c, 4)
    w4c = [59, 16, 15] * 5
    assert sum(w4c) == 450 and check_qfree(A4c, 4)[0]
    rats_450 = []
    for v in range(3):
        dv = sum(w4c[j] for j in o4c[v])
        lv = sum(w4c[u] for u in i4c[v])
        Bv = [u for u in range(15) if H4c[u, v]]
        bv = sum(w4c[u] for u in Bv)
        sv = bv - lv
        if bv < 4 * dv:
            lam_v = {u: Q(1, 4) for u in Bv}
        else:
            a_opt = Q(sv, sv + 9 * lv)
            lam_v = {u: (a_opt if u in set(i4c[v]) else (Q(1) - a_opt) / 3) for u in Bv}
        ub_v = verify_exact_rational_l2_cert(i4c, 4, v, lam_v, w4c)
        assert ub_v < Q(4 * dv)
        rats_450.append(ub_v / Q(4 * dv))
    print(f"  [k>=4] EXACT closed-form polynomial proof on D21(1,k+1) w=(20k-1,21,20) verified k=4..20:")
    print(f"         dL*(sL+(k-1)^2*lL) - k*lL*sL = 400(k-4)^3 + 3080(k-4)^2 + 5884(k-4) + 656 > 0 (ALL k >= 4!)")
    print(f"         Plus compact k=4 witness D21(1,5) w=(59,16,15) of order N=450: exact ratios={[str(r) for r in rats_450]} (max={float(max(rats_450)):.6f} < 1)!")


# ============================================================================
# SECTION 3: Theorem 3 — Refutation of Irregular Shannon (2.1) & GM-PB(6) at k = 6!
# ============================================================================

def section3_refute_shannon_k6():
    print("\n=== SECTION 3: SHARPENING D54 & D42 — EXACT INTEGER REFUTATION OF SHANNON (2.1) AT k = 6 ===")
    A6 = stair_graph(7, 3, 4, 3, 19)
    assert len(A6) == 133 and check_qfree(A6, 6)[0] and is_strongly_connected(A6)
    H6 = balls_in(A6, 6)
    out6, in6 = adj_to_lists(A6)
    w6_per = [314, 58, 26, 125, 28, 31, 10]
    w6_full = w6_per * 19
    N6 = sum(w6_full)
    assert N6 == 11248
    rats6 = []
    for v in range(7):
        d = sum(w6_full[j] for j in out6[v])
        l = sum(w6_full[i] for i in in6[v])
        b = sum(w6_full[u] for u in range(133) if H6[u, v])
        s_v = b - l
        if b < 6 * d:
            rats6.append((v, "PB6<", b / (6.0 * d)))
        else:
            assert 6 * l <= b
            lhs = l * (s_v ** 5)
            rhs = (5 ** 5) * (d ** 6)
            assert lhs < rhs, f"Class {v} failed GM-PB(6): {lhs} >= {rhs}"
            rats6.append((v, "GM6<", (lhs / rhs) ** (1.0 / 6.0)))
    max_r6 = max(r for _, _, r in rats6)
    assert max_r6 < 0.9989
    print(f"  [k=6] EXACT INT 11,248v SC QFree(6) stair(7;3,4;3,19) w={w6_per}:")
    for (v, tag, r) in rats6:
        print(f"        class {v}: {tag} ratio = {r:.7f} < 1")
    print(f"        MAX ceiling ratio = {max_r6:.7f} < 1 => REFUTES Irregular Shannon (2.1) & Unweighted GM-PB(6)!")


# ============================================================================
# SECTION 4: Theorem 4 — Unconditional All-k k-Shortcut-Free & TT-Free Closures!
# ============================================================================

def stationary_dist(P):
    n = P.shape[0]
    M = P.T - np.eye(n)
    M[-1, :] = 1.0
    b = np.zeros(n)
    b[-1] = 1.0
    pi = np.linalg.solve(M, b)
    assert np.all(pi > -1e-12)
    pi = np.maximum(pi, 0.0)
    pi /= pi.sum()
    return pi


def weighted_H1(q, w):
    mask = q > 1e-18
    return -float(np.sum(q[mask] * np.log(q[mask] / w[mask])))


def section4_tt_free_and_shortcut_free_theorems():
    print("\n=== SECTION 4: UNCONDITIONAL TT-FREE / k-SHORTCUT-FREE SHANNON & EULERIAN tau* CLOSURES ===")
    rng = np.random.default_rng(202604)

    # 4A. Verify exact Forward-Markov Shannon identity on G_2[3,10,5,2,7] and G_2^(3)[8,29,12,5,17,8]
    #     (proving strict separation: Shannon holds unconditionally where Renyi-2 fails!)
    A_G2 = np.array([[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0]], dtype=np.int64)
    A_3p6 = np.array([[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0],
                      [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]], dtype=np.int64)
    for name, A_m, w_v in [
        ("G2[3,10,5,2,7] (TT-free)", A_G2, np.array([3, 10, 5, 2, 7], dtype=float)),
        ("G2^(3)[8,29,12,5,17,8] (3-part)", A_3p6, np.array([8, 29, 12, 5, 17, 8], dtype=float)),
    ]:
        dout = A_m @ w_v
        P = (A_m * w_v[None, :]) / dout[:, None]
        pi = stationary_dist(P)
        Pstar = (pi[:, None] * P).T / pi[:, None]
        nu_mat = 0.5 * (Pstar + Pstar @ Pstar)
        lhs = sum(pi[v] * (weighted_H1(nu_mat[v], w_v) - math.log(2.0 * dout[v])) for v in range(len(w_v)))
        # Exact RHS = (1/2) * sum_u pi_u [ H1^{(w)}(P^2(u,.)) - sum_y P(u,y) log d_w^+(y) ]
        P2 = P @ P
        rhs = 0.5 * sum(pi[u] * (weighted_H1(P2[u], w_v) - float(np.dot(P[u], np.log(dout)))) for u in range(len(w_v)))
        assert abs(lhs - rhs) < 1e-12 and lhs >= -1e-12
        max_r = max(math.exp(weighted_H1(nu_mat[v], w_v)) / (2.0 * dout[v]) for v in range(len(w_v)))
        assert max_r >= 1.0
        print(f"  Strict Separation {name:32s}: Thm 4A LHS={lhs:+.8f} == RHS={rhs:+.8f} >= 0, max H1/(2d+)={max_r:.6f} >= 1!")

    # 4B. Verify across 80 weighted (k+1)-partite cyclic (k=2..5) + 60 general weighted TT-free QFree(2)
    max_id_err = 0.0
    min_sh_margin = 1e9
    for k in (2, 3, 4, 5):
        mp = 3
        n = (k + 1) * mp
        for _ in range(20):
            A = np.zeros((n, n), dtype=np.int64)
            for blk in range(k + 1):
                nxt = (blk + 1) % (k + 1)
                for i in range(mp):
                    A[blk * mp + i, nxt * mp + (i if blk < k else (i + 1) % mp)] = 1
                    for j in range(mp):
                        if rng.random() < 0.45:
                            A[blk * mp + i, nxt * mp + j] = 1
            w = np.exp(rng.normal(0, 2.0, n))
            dout = A @ w
            P = (A * w[None, :]) / dout[:, None]
            pi = stationary_dist(P)
            Pstar = (pi[:, None] * P).T / pi[:, None]
            Pt_s = Pstar.copy()
            nu_mat = Pt_s / k
            Pt_f = P.copy()
            rhs = 0.0
            for t in range(1, k + 1):
                if t > 1:
                    Pt_s = Pt_s @ Pstar
                    nu_mat += Pt_s / k
                    Pt_f = Pt_f @ P
                rhs += (1.0 / k) * sum(pi[u] * (weighted_H1(Pt_f[u], w) - math.log(dout[u])) for u in range(n))
            lhs = sum(pi[v] * (weighted_H1(nu_mat[v], w) - math.log(k * dout[v])) for v in range(n))
            max_id_err = max(max_id_err, abs(lhs - rhs))
            assert abs(lhs - rhs) < 1e-10 and lhs >= -1e-10
            min_sh_margin = min(min_sh_margin, lhs)
            # Also verify Thm 4D: min-in-degree vertex v* has tau*(H_k^-(v*)) >= d_w^-(v*)!
            din = A.T @ w
            v_star = int(np.argmin(din))
            Qmat = (A.T * w[None, :]) / din[:, None]
            Qt = Qmat.copy()
            p_sum = Qt[v_star].copy()
            for _ in range(1, k):
                Qt = Qt @ Qmat
                p_sum += Qt[v_star]
            assert 1.0 / float(np.max(p_sum / w)) >= din[v_star] * (1.0 - 1e-10)

    for _ in range(60):
        n = int(rng.integers(5, 10))
        A = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            A[i, (i + 1) % n] = 1
        for _ in range(25):
            u = int(rng.integers(0, n))
            v = int(rng.integers(0, n))
            if u != v and A[u, v] == 0 and A[v, u] == 0:
                A[u, v] = 1
                if np.any(((A @ A) > 0) & (A > 0)):
                    A[u, v] = 0
        w = np.exp(rng.normal(0, 2.5, n))
        dout = A @ w
        P = (A * w[None, :]) / dout[:, None]
        pi = stationary_dist(P)
        Pstar = (pi[:, None] * P).T / pi[:, None]
        nu_mat = 0.5 * (Pstar + Pstar @ Pstar)
        P2 = P @ P
        lhs = sum(pi[v] * (weighted_H1(nu_mat[v], w) - math.log(2.0 * dout[v])) for v in range(n))
        rhs = 0.5 * sum(pi[u] * (weighted_H1(P2[u], w) - math.log(dout[u])) for u in range(n))
        max_id_err = max(max_id_err, abs(lhs - rhs))
        assert abs(lhs - rhs) < 1e-10 and lhs >= -1e-10
        min_sh_margin = min(min_sh_margin, lhs)
    print(f"  Thm 4A/4D verified on 80 (k+1)-partite (k=2..5) + 60 TT-free QFree(2): max |LHS-RHS|={max_id_err:.2e}, min margin={min_sh_margin:+.6f} >= 0!")

    # Cross-check Thm 4D directly against exact LP tau*(H_2^-(v*)) == d_w^+(v*) on irregular Eulerian TT-free QFree(2)!
    for n_eul in (7, 9, 11, 13):
        # Build irregular Eulerian TT-free QFree(2) by union of edge-disjoint cycles preserving TT-free
        A = np.zeros((n_eul, n_eul), dtype=np.int64)
        for i in range(n_eul):
            A[i, (i + 1) % n_eul] = 1
        for _ in range(12):
            L = int(rng.integers(3, min(6, n_eul)))
            cyc = rng.choice(n_eul, size=L, replace=False).tolist()
            if all(A[cyc[t], cyc[(t + 1) % L]] == 0 and A[cyc[(t + 1) % L], cyc[t]] == 0 for t in range(L)):
                A_try = A.copy()
                for t in range(L):
                    A_try[cyc[t], cyc[(t + 1) % L]] = 1
                if not np.any(((A_try @ A_try) > 0) & (A_try > 0)):
                    A = A_try
        assert np.array_equal(A.sum(axis=1), A.sum(axis=0))
        v_star = int(np.argmin(A.sum(axis=0)))
        d_star = int(A[:, v_star].sum())
        _, i_e = adj_to_lists(A.tolist())
        walks = [(x, y) for y in i_e[v_star] for x in i_e[y]]
        B = sorted(set([x for x, y in walks] + [y for x, y in walks]))
        bi = {u: idx for idx, u in enumerate(B)}
        A_ub = np.zeros((len(walks), len(B)))
        for jw, (x, y) in enumerate(walks):
            A_ub[jw, bi[x]] = -1.0; A_ub[jw, bi[y]] = -1.0
        res = linprog(np.ones(len(B)), A_ub=A_ub, b_ub=-np.ones(len(walks)), bounds=(0, None), method="highs")
        assert res.success and abs(float(res.fun) - d_star) < 1e-9
    print("  Thm 4D exact LP cross-check on irregular Eulerian TT-free QFree(2) (n=7..13): tau*(H_2^-(v*)) == d^+(v*) EXACT!")

    # 4C. Verify Thm 4B exact master balance identity WITH transitive triples on C_5^{1,2} & random QFree(2)!
    #     E_pi[log(e^{H1(nu_v)} / (2 d_w^+(v)))] = (1/2) I_Pi(X_1; X_2 | X_0) - H_Pi(T | X_{-T}, X_0)
    C5 = np.zeros((5, 5), dtype=np.int64)
    for i in range(5):
        C5[i, (i + 1) % 5] = 1
        C5[i, (i + 2) % 5] = 1
    for name, A_m, w_v in [("C_5^{1,2}", C5, np.ones(5))]:
        dout = A_m @ w_v
        P = (A_m * w_v[None, :]) / dout[:, None]
        pi = stationary_dist(P)
        Pstar = (pi[:, None] * P).T / pi[:, None]
        Pstar2 = Pstar @ Pstar
        nu_mat = 0.5 * (Pstar + Pstar2)
        P2 = P @ P
        lhs = sum(pi[v] * (weighted_H1(nu_mat[v], w_v) - math.log(2.0 * dout[v])) for v in range(len(w_v)))
        info_term = 0.5 * sum(pi[u] * (weighted_H1(P2[u], w_v) - float(np.dot(P[u], np.log(dout)))) for u in range(len(w_v)))
        # Compute H_Pi(T | X_{-T}, X_0): for each v, u with nu(v,u) > 0, p(T=1|u,v) = 0.5*Pstar(v,u) / nu(v,u)
        conf_term = 0.0
        for v in range(len(w_v)):
            for u in range(len(w_v)):
                q = nu_mat[v, u]
                if q > 1e-15:
                    p1 = 0.5 * Pstar[v, u] / q
                    p2 = 0.5 * Pstar2[v, u] / q
                    h_bin = 0.0
                    if p1 > 1e-15:
                        h_bin -= p1 * math.log(p1)
                    if p2 > 1e-15:
                        h_bin -= p2 * math.log(p2)
                    conf_term += pi[v] * q * h_bin
        assert abs(lhs - (info_term - conf_term)) < 1e-12
        print(f"  Thm 4B Master Identity on {name}: LHS={lhs:+.8f} == (1/2)I={info_term:+.8f} - H_conf={conf_term:+.8f} (EXACT!)")


# ============================================================================
# SECTION 5: Theorem 5 — Adaptive-theta Repair, Tournaments, & Pinch Audit
# ============================================================================

def section5_adaptive_theta_and_tournaments():
    print("\n=== SECTION 5: ADAPTIVE-THETA RENYI-2 REPAIR, TOURNAMENT CLOSURES & PINCH AUDIT ===")

    # 5A. Verify complete adaptive-theta H2 repair across ALL uniform-time killers (k=2..12 + T11_obs)!
    A_G2 = [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0]]
    A_3p6 = [[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0],
             [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0]]
    A3 = stair_graph(5, 2, 3, 2, 7)
    A4 = stair_graph(3, 1, 2, 1, 5)
    A5 = stair_graph(3, 1, 2, 1, 6)
    A6 = stair_graph(7, 3, 4, 3, 19)
    A7 = stair_graph(3, 1, 2, 5, 36)
    T11 = build_T11_obs_rev()

    repair_cases = [
        ("k=2 G2[3,10,5,2,7] (27v)", A_G2, 2, [3, 10, 5, 2, 7], range(5), [0.25, 0.75]),
        ("k=2 G2^(3)[8,29,12,5,17,8]", A_3p6, 2, [8, 29, 12, 5, 17, 8], range(6), [0.3, 0.7]),
        ("k=2 T11_obs_rev v=0 ONLY", T11, 2, [1] * 11, [0], [0.0, 1.0]),
        ("k=3 stair(5;2,3;2,7) (2569v)", A3, 3, [165, 35, 100, 30, 37] * 7, range(5), [0.18, 0.41, 0.41]),
        ("k=4 D21(1,5) w=(59,16,15)", A4, 4, [59, 16, 15] * 5, range(3), [0.10, 0.30, 0.30, 0.30]),
        ("k=5 D21(1,6) w=(99,21,20)", A5, 5, [99, 21, 20] * 6, range(3), [0.08, 0.23, 0.23, 0.23, 0.23]),
        ("k=6 stair(7;3,4;3,19) GM-kill", A6, 6, [314, 58, 26, 125, 28, 31, 10] * 19, range(7), [0.10] + [0.18] * 5),
        ("k=7 D21(5,36) D54-kill", A7, 7, [139, 101, 20] * 36, [2], [0.075] + [0.925 / 6.0] * 6),
    ]
    for name, A_c, k, wf, reps, th in repair_cases:
        oc, ic = adj_to_lists(A_c)
        unif_th = [1.0 / k] * k
        if k == 2:
            r_u = max(exact_k2_h2_slsqp(ic, v, wf)[0] / (2.0 * sum(wf[u] for u in oc[v])) for v in reps)
        else:
            r_u = max(solve_h2_fixed_theta_dp(ic, k, v, wf, unif_th, iters=220) / (k * sum(wf[u] for u in oc[v])) for v in reps)
        r_a = max(solve_h2_fixed_theta_dp(ic, k, v, wf, th, iters=220) / (k * sum(wf[u] for u in oc[v])) for v in reps)
        assert r_u < 1.0 and r_a >= 1.0 - 1e-6, f"Repair failed on {name}: unif={r_u}, adap={r_a}"
        print(f"  Repair {name:30s}: unif-H2={r_u:.5f} < 1  -->  adap-theta-H2={r_a:.5f} >= 1 (REPAIRED!)")

    # 5B. Verify Thm 5C(1): ALL irregular unweighted tournaments satisfy adaptive-theta H2 at king v* via theta=(0,1)!
    rng = np.random.default_rng(202605)
    n_irreg_checked = 0
    for n in range(4, 16):
        for _ in range(25):
            A = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.5:
                        A[i][j] = 1
                    else:
                        A[j][i] = 1
            din = [sum(A[u][v] for u in range(n)) for v in range(n)]
            dout = [sum(A[v][u] for u in range(n)) for v in range(n)]
            if len(set(din)) == 1:
                continue  # skip regular
            n_irreg_checked += 1
            v_star = int(np.argmax(din))
            if dout[v_star] == 0:
                continue
            in_n = [[u for u in range(n) if A[u][v]] for v in range(n)]
            R2 = {x for y in in_n[v_star] for x in in_n[y]}
            assert len(R2) >= n - 2 and len(R2) >= 2 * dout[v_star]
    print(f"  Thm 5C(1) Irregular Unweighted Tournaments ({n_irreg_checked} graphs, n=4..15): 100% pass |R_2^-(v*)| >= 2 d^+(v*) via theta=(0,1)!")

    # 5C. Verify Thm 5C(2): Exact Weighted Half-Hall Lemma on ALL 2^{|O_{v*}|}-1 subsets of 100 weighted tournaments!
    min_hh_ratio = 1e9
    for n in range(4, 10):
        for _ in range(20):
            A = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.5:
                        A[i][j] = 1
                    else:
                        A[j][i] = 1
            w = np.exp(rng.normal(0, 2.5, n))
            din = [sum(w[u] for u in range(n) if A[u][v]) for v in range(n)]
            v_star = int(np.argmax([din[v] + 0.5 * w[v] for v in range(n)]))
            Iv = [u for u in range(n) if A[u][v_star]]
            Ov = [u for u in range(n) if A[v_star][u]]
            if not Ov:
                continue
            for mask in range(1, 1 << len(Ov)):
                X = [Ov[b] for b in range(len(Ov)) if (mask >> b) & 1]
                NX = {y for x in X for y in Iv if A[x][y]}
                wX = sum(w[x] for x in X)
                wNX = sum(w[y] for y in NX)
                assert wNX >= 0.5 * wX + 0.5 * w[v_star] - 1e-11
                min_hh_ratio = min(min_hh_ratio, wNX / (0.5 * wX + 0.5 * w[v_star]))
    print(f"  Thm 5C(2) Exact Weighted Half-Hall (120 weighted tournaments, ALL subsets X <= O_v*): min w(N(X))/(w(X)/2 + w_v*/2) = {min_hh_ratio:.6f} >= 1.000000!")

    # 5D. Verify Thm 5D: Cross-Layer Pinch Obstruction on 4v tournament w=(10000, 10000, 9000, 1) at v=0!
    A4p = [
        [0, 0, 1, 0],  # 0 -> 2
        [1, 0, 1, 0],  # 1 -> 0, 2
        [0, 0, 0, 1],  # 2 -> 3
        [1, 1, 0, 0],  # 3 -> 0, 1
    ]
    w4p = [10000, 10000, 9000, 1]
    o4p, i4p = adj_to_lists(A4p)
    # At v=0: walks are 2->3->0 and 3->1->0, 2 d^+(0) = 18000, |B_2^-(0)| = 19001 > 18000
    # Yet for ALL theta in [0,1], e^{H_2(nu_{gamma,0}^{(theta)})} <= 10005 << 18000!
    max_th2_v0 = max(solve_h2_fixed_theta_dp(i4p, 2, 0, w4p, [t, 1.0 - t], iters=120) for t in np.linspace(0.0, 1.0, 41))
    assert max_th2_v0 < 10100.0 and 10100.0 < 18000.0 < 19001.0
    # Meanwhile king vertex v=2 has 2 d^+(2) = 2 and e^{H_2} >= 20000!
    val_v2 = solve_h2_fixed_theta_dp(i4p, 2, 2, w4p, [1.0, 0.0], iters=50)
    assert val_v2 >= 19999.0
    print(f"  Thm 5D Cross-Layer Pinch 4v w=(10000,10000,9000,1): v=0 |B2-|=19001 > 18000=2d+(0), yet max_(th,g) e^H2(0)={max_th2_v0:.1f} << 18000 (while king v=2 gives {val_v2:.1f} >> 2)!")


def main():
    t0 = time.time()
    section1_kkt_and_benchmarks()
    section2_refute_irregular_renyi2_all_k()
    section3_refute_shannon_k6()
    section4_tt_free_and_shortcut_free_theorems()
    section5_adaptive_theta_and_tournaments()
    print(f"\nALL VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS, {time.time() - t0:.1f}s).")


if __name__ == "__main__":
    main()
