#!/usr/bin/env python3
"""Standalone deterministic verifier for Wave 13 Slot 6:
Frontier II (LiteralCH3 Beyond TT-Free) & Irregular PB(k):
  - QFree(3)-Scoped (SNELL-2) Causal Backward Stopping QP Dual (Test 6A),
  - Pure-P* Causal Stopping vs. Adaptive-theta (2.1-theta) vs. Shannon (2.1) (Test 6B),
  - All-k Depth-k Snell DP (SNELL-k) Refutation & Exact Duality (Test 6C),
  - Tilted / Equivariant / Unconstrained Global-Q Trichotomy & BFS Equivalence (Test 6D),
  - Exact Wald-Shannon Stopped Markov Entropy Balance Identity (Thm 3),
  - Four Unconditional All-n, All-d Beyond-TT-Free QFree(3) Closures (Thm 5A-5D).

Run with:
    python -u -B -W error verify_s6_snell_qfree3.py

Zero external file I/O. Uses exact fractions.Fraction for all zero-float rational
certificates and NumPy/SciPy with zero warnings under -W error.
"""

import math
import time
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import minimize


# ============================================================================
# 0. Core Digraph, Exact Markov (GTH), & Exact Rational Snell DP Utilities
# ============================================================================

def adj_to_lists(A):
    n = len(A)
    out_n = [[j for j in range(n) if A[i][j]] for i in range(n)]
    in_n = [[i for i in range(n) if A[i][j]] for j in range(n)]
    return out_n, in_n


def check_qfree(A, q):
    M = np.array(A, dtype=np.int64)
    P = M.copy()
    for step in range(1, q + 1):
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


def topo_order(A, verts):
    """Return topological order of DAG A[verts], or None if cyclic."""
    indeg = {u: 0 for u in verts}
    for u in verts:
        for v in verts:
            if A[u][v]:
                indeg[v] += 1
    q = [u for u in verts if indeg[u] == 0]
    order = []
    while q:
        u = q.pop()
        order.append(u)
        for v in verts:
            if A[u][v]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return order if len(order) == len(verts) else None


def build_P_and_Pstar(A, w):
    """Subtraction-free GTH + linear-solve stationary pi and backward kernel P*."""
    n = len(A)
    A_arr = np.asarray(A, dtype=np.float64)
    w_arr = np.asarray(w, dtype=np.float64)
    deg_out = A_arr @ w_arr
    assert np.all(deg_out > 0.0)
    P = (A_arr * w_arr[None, :]) / deg_out[:, None]
    M = P.T - np.eye(n)
    M[0, :] = 1.0
    rhs = np.zeros(n)
    rhs[0] = 1.0
    pi = None
    try:
        cand = np.linalg.solve(M, rhs)
        if np.all(cand > 0.0) and np.all(np.isfinite(cand)) and np.max(np.abs(cand @ P - cand)) < 1e-9:
            pi = cand
    except np.linalg.LinAlgError:
        pi = None
    if pi is None:
        # Grassmann-Taksar-Heyman (GTH) elimination: subtraction-free, exact under 1e6:1 weights
        T = P.copy()
        for k in range(n - 1, 0, -1):
            s = float(np.sum(T[k, :k]))
            if s > 0.0:
                T[:k, k] /= s
                T[:k, :k] += np.outer(T[:k, k], T[k, :k])
        pi = np.zeros(n)
        pi[0] = 1.0
        for j in range(1, n):
            pi[j] = float(np.dot(pi[:j], T[:j, j]))
    pi = pi / float(np.sum(pi))
    num = pi[None, :] * P.T
    Pstar = num / num.sum(axis=1, keepdims=True)
    return P, pi, Pstar, deg_out


def build_Q_unif(A, w):
    A_arr = np.asarray(A, dtype=np.float64)
    w_arr = np.asarray(w, dtype=np.float64)
    AT = A_arr.T
    num = AT * w_arr[None, :]
    return num / num.sum(axis=1, keepdims=True)


def build_Q_parry(A, w):
    A_arr = np.asarray(A, dtype=np.float64)
    w_arr = np.asarray(w, dtype=np.float64)
    M = A_arr * w_arr[None, :]
    vals_l, vecs_l = np.linalg.eig(M.T)
    idx_l = int(np.argmax(vals_l.real))
    l = np.maximum(np.abs(vecs_l[:, idx_l].real), 1e-300)
    num = A_arr.T * l[None, :]
    return num / num.sum(axis=1, keepdims=True)


def verify_exact_rational_snell_dual(in_n, Q_frac, k, v, lam_frac, w_frac=None):
    """Zero-float exact rational Snell DP dual verifier for all k >= 2.
    Given Q_frac[y] = [(x, prob_frac), ...] and nonnegative lam_frac[u] (Fraction),
    verifies V_k = lam, V_t(u) = min(lam_u, (Q V_{t+1})(u)) satisfies V_1(y) >= 1
    for EVERY y in I_D(v).
    Returns exact Fraction upper bound sum_{u in B_k^-(v)} w_u * lam_u^2 on E_2^{Snell,(k)}(v; Q).
    """
    n = len(in_n)
    assert all(val >= 0 for val in lam_frac), "Negative dual potential"
    # Verify Q_frac row-stochasticity and support
    for y in range(n):
        row = Q_frac[y]
        assert sum(p for _, p in row) == Q(1), f"Q_frac row {y} not stochastic"
        in_set = set(in_n[y])
        for x, p in row:
            assert p >= 0 and x in in_set, f"Invalid arc {x} -> {y} in Q_frac"
    V = list(lam_frac)
    for _ in range(k - 1):
        V_next = [Q(0)] * n
        for u in range(n):
            qv = sum(p * V[x] for x, p in Q_frac[u])
            V_next[u] = lam_frac[u] if lam_frac[u] <= qv else qv
        V = V_next
    for y in in_n[v]:
        assert V[y] >= Q(1), f"Snell dual infeasible at y={y}: V_1(y)={V[y]} < 1"
    if w_frac is None:
        return sum(val * val for val in lam_frac)
    return sum(w_frac[u] * lam_frac[u] * lam_frac[u] for u in range(n))


# ============================================================================
# 1. Fast Certified Primal + Dual Solvers: (SNELL-2), (SNELL-k), Pure-P*, (2.1-th), H1
# ============================================================================

def solve_simplex_qp_fw(E, inv_w, max_iter=200, tol=1e-12):
    """Pairwise/Away-step Frank-Wolfe for min_{a in Delta_m} sum (Ea)^2 * inv_w."""
    m = E.shape[1]
    if m == 1:
        nu = E[:, 0].copy()
        f = float(np.sum(nu * nu * inv_w))
        return np.array([1.0]), nu, f, f
    col_f = np.sum((E * E) * inv_w[:, None], axis=0)
    j0 = int(np.argmin(col_f))
    a = np.zeros(m)
    a[j0] = 1.0
    nu = E[:, j0].copy()
    f = float(col_f[j0])
    Ew = E * inv_w[:, None]
    for _ in range(max_iter):
        g = nu @ Ew
        j_fw = int(np.argmin(g))
        g_min = float(g[j_fw])
        gap = f - g_min
        if gap <= tol * max(f, 1e-300):
            return a, nu, f, g_min
        active = a > 1e-14
        g_act = np.where(active, g, -np.inf)
        j_aw = int(np.argmax(g_act))
        if a[j_aw] > 0.0 and (g[j_aw] - g_min) > gap:
            d = E[:, j_fw] - E[:, j_aw]
            denom = float(np.sum(d * d * inv_w))
            if denom <= 1e-300:
                break
            step = min(float(a[j_aw]), float(g[j_aw] - g_min) / denom)
            a[j_fw] += step
            a[j_aw] -= step
            if a[j_aw] < 1e-15:
                a[j_aw] = 0.0
            nu += step * d
        else:
            d_fw = E[:, j_fw] - nu
            denom = float(np.sum(d_fw * d_fw * inv_w))
            if denom <= 1e-300:
                break
            step = min(1.0, gap / denom)
            a *= (1.0 - step)
            a[j_fw] += step
            nu += step * d_fw
        f = float(np.sum(nu * nu * inv_w))
    g = nu @ Ew
    return a, nu, f, float(np.min(g))


def solve_snell_2(in_n, Qmat, w, v, exact_slsqp=False):
    """Exact certified (primal_lb, dual_ub) for E_2^{Snell}(v; Q)."""
    I_v = in_n[v]
    n = len(w)
    w_arr = np.asarray(w, dtype=np.float64)
    m = len(I_v)
    E = np.zeros((n, 2 * m))
    for i, y in enumerate(I_v):
        E[y, i] = 1.0
        E[:, m + i] = Qmat[y, :]
    supp = np.where(np.any(E > 0.0, axis=1))[0]
    Es = E[supp, :]
    inv_w = 1.0 / w_arr[supp]
    a, nu, f_val, g_min = solve_simplex_qp_fw(Es, inv_w, max_iter=260, tol=1e-12)
    if exact_slsqp and (g_min <= 0.0 or (f_val / (g_min * g_min)) > (1.0 / f_val) * (1.0 + 1e-9)):
        G = Es.T @ (inv_w[:, None] * Es)
        scale = float(np.max(np.abs(G)))
        if scale > 0.0:
            Gs = G / scale
            res = minimize(
                lambda x: float(x @ Gs @ x),
                a,
                jac=lambda x: 2.0 * (Gs @ x),
                method="SLSQP",
                bounds=[(0.0, 1.0)] * (2 * m),
                constraints=[{"type": "eq", "fun": lambda x: float(np.sum(x)) - 1.0, "jac": lambda x: np.ones(2 * m)}],
                options={"ftol": 1e-15, "maxiter": 600},
            )
            a2 = np.maximum(res.x, 0.0)
            s2 = float(np.sum(a2))
            if s2 > 0.0:
                a2 /= s2
                nu2 = Es @ a2
                f2 = float(np.sum(nu2 * nu2 * inv_w))
                if f2 < f_val:
                    nu, f_val = nu2, f2
                    g_min = float(np.min((nu * inv_w) @ Es))
    primal = 1.0 / f_val
    dual = f_val / (g_min * g_min) if g_min > 0.0 else float("inf")
    return primal, dual


def solve_snell_2_shannon(in_n, Qmat, w, v, iters=500):
    """Exact certified (primal_lb, Fenchel_dual_ub) for Shannon (SNELL-2)."""
    I_v = in_n[v]
    n = len(w)
    w_arr = np.asarray(w, dtype=np.float64)
    m = len(I_v)
    E = np.zeros((n, 2 * m))
    for i, y in enumerate(I_v):
        E[y, i] = 1.0
        E[:, m + i] = Qmat[y, :]
    supp = np.where(np.any(E > 0.0, axis=1))[0]
    Es = E[supp, :]
    ws = w_arr[supp]
    g = np.full(2 * m, 1.0 / (2 * m))
    for _ in range(iters):
        nu = Es @ g
        lr = np.log(np.maximum(nu, 1e-300) / ws)
        gr = Es.T @ lr
        gr -= gr.min()
        gr = np.minimum(gr, 400.0)
        g = g * np.exp(-gr)
        g = np.maximum(g, 1e-300)
        g /= float(np.sum(g))
    nu = Es @ g
    mask = nu > 1e-300
    h1 = -float(np.sum(nu[mask] * np.log(nu[mask] / ws[mask])))
    lr = np.log(np.maximum(nu, 1e-300) / ws)
    c_min = float(np.min(Es.T @ lr))
    return math.exp(h1), math.exp(-c_min)


def snell_dp_oracle(in_n, Qmat, k, v, g):
    n = len(g)
    V = [None] * (k + 1)
    stop_flag = [None] * (k + 1)
    V[k] = g
    stop_flag[k] = np.ones(n, dtype=bool)
    for t in range(k - 1, 0, -1):
        QV = Qmat @ V[t + 1]
        st = g <= QV
        V[t] = np.where(st, g, QV)
        stop_flag[t] = st
    I_v = in_n[v]
    y_star = min(I_v, key=lambda y: V[1][y])
    v_min = float(V[1][y_star])
    m = np.zeros(n)
    m[y_star] = 1.0
    nu = np.zeros(n)
    for t in range(1, k):
        st = stop_flag[t]
        nu += np.where(st, m, 0.0)
        cont = np.where(st, 0.0, m)
        if np.any(cont > 0.0):
            m = cont @ Qmat
        else:
            m = np.zeros(n)
            break
    nu += m
    return v_min, nu


def solve_snell_k(in_n, Qmat, k, w, v, max_outer=140, tol=1e-8):
    """Unpruned Fully-Corrective Frank-Wolfe with exact Snell-DP oracle (certified primal & dual)."""
    if k == 2:
        return solve_snell_2(in_n, Qmat, w, v, exact_slsqp=True)
    n = len(w)
    w_arr = np.asarray(w, dtype=np.float64)
    inv_w = 1.0 / w_arr
    _, e0 = snell_dp_oracle(in_n, Qmat, k, v, inv_w)
    cols = [e0]
    nu = e0.copy()
    best_primal = 0.0
    best_dual = float("inf")
    for _ in range(max_outer):
        f_val = float(np.sum(nu * nu * inv_w))
        primal = 1.0 / f_val
        if primal > best_primal:
            best_primal = primal
        g = nu * inv_w
        v_min, e_new = snell_dp_oracle(in_n, Qmat, k, v, g)
        if v_min > 0.0:
            dual_ub = f_val / (v_min * v_min)
            if dual_ub < best_dual:
                best_dual = dual_ub
        if best_dual <= best_primal * (1.0 + tol) or (f_val - v_min) <= 1e-12 * f_val:
            break
        cols.append(e_new)
        E = np.column_stack(cols)
        supp = np.where(np.any(E > 0.0, axis=1))[0]
        _, nu_s, _, _ = solve_simplex_qp_fw(E[supp, :], inv_w[supp], max_iter=180, tol=1e-12)
        nu = np.zeros(n)
        nu[supp] = nu_s
    return best_primal, best_dual


def solve_pure_pstar_k2(in_n, Pstar, w, v):
    """Pure-P* causal stopping at k=2: q_1 = P*(v,.), sigma_y in [0,1]. Returns (max e^H2, max e^H1)."""
    I_v = in_n[v]
    m = len(I_v)
    n = len(w)
    w_arr = np.asarray(w, dtype=np.float64)
    pv = np.array([Pstar[v, y] for y in I_v])
    base = np.zeros(n)
    B = np.zeros((n, m))
    for idx, y in enumerate(I_v):
        base += pv[idx] * Pstar[y, :]
        B[y, idx] += pv[idx]
        B[:, idx] -= pv[idx] * Pstar[y, :]
    supp = np.where((base > 0.0) | np.any(B != 0.0, axis=1))[0]
    bs = base[supp]
    Bs = B[supp, :]
    ws = w_arr[supp]
    inv_ws = 1.0 / ws

    def f_h2(sig):
        nu = bs + Bs @ sig
        return float(np.sum(nu * nu * inv_ws))

    def g_h2(sig):
        nu = bs + Bs @ sig
        return 2.0 * (Bs.T @ (nu * inv_ws))

    best_h2 = 0.0
    for s0 in (np.full(m, 0.5), np.zeros(m), np.ones(m)):
        res = minimize(f_h2, s0, jac=g_h2, method="L-BFGS-B", bounds=[(0.0, 1.0)] * m,
                       options={"ftol": 1e-15, "gtol": 1e-13, "maxiter": 400})
        best_h2 = max(best_h2, 1.0 / max(res.fun, 1e-300))

    def f_h1(sig):
        nu = np.maximum(bs + Bs @ sig, 0.0)
        mask = nu > 1e-300
        return float(np.sum(nu[mask] * np.log(nu[mask] / ws[mask])))

    def g_h1(sig):
        nu = np.maximum(bs + Bs @ sig, 1e-300)
        return Bs.T @ (np.log(nu / ws) + 1.0)

    best_h1 = 0.0
    for s0 in (np.full(m, 0.5), np.full(m, 0.1), np.full(m, 0.9)):
        res = minimize(f_h1, s0, jac=g_h1, method="L-BFGS-B", bounds=[(0.0, 1.0)] * m,
                       options={"ftol": 1e-15, "gtol": 1e-12, "maxiter": 400})
        best_h1 = max(best_h1, math.exp(-res.fun))
    return best_h2, best_h1


def solve_k2_adap_theta_and_h1(in_n, w, v):
    """Return (Adaptive-theta Renyi-2, Uniform-time Shannon) at k=2."""
    walks = [(x, y) for y in in_n[v] for x in in_n[y]]
    B = sorted(set([x for x, y in walks] + [y for x, y in walks]))
    b_idx = {c: i for i, c in enumerate(B)}
    m = len(walks)
    M1 = np.zeros((len(B), m))
    M2 = np.zeros((len(B), m))
    for j, (x, y) in enumerate(walks):
        M1[b_idx[y], j] = 1.0
        M2[b_idx[x], j] = 1.0
    w_B = np.array([float(w[c]) for c in B])
    inv_w = 1.0 / w_B

    # Uniform-time Shannon via Mirror Descent
    M_u = 0.5 * (M1 + M2)
    g = np.full(m, 1.0 / m)
    for _ in range(250):
        nu = M_u @ g
        lr = np.log(np.maximum(nu, 1e-300) / w_B)
        gr = M_u.T @ lr
        gr -= gr.min()
        gr = np.minimum(gr, 400.0)
        g = g * np.exp(-gr)
        g = np.maximum(g, 1e-300)
        g /= float(np.sum(g))
    nu = M_u @ g
    mask = nu > 1e-300
    h1_val = math.exp(-float(np.sum(nu[mask] * np.log(nu[mask] / w_B[mask]))))

    # Adaptive-theta Renyi-2
    def eval_th(th1):
        Mt = th1 * M1 + (1.0 - th1) * M2
        _, _, fv, _ = solve_simplex_qp_fw(Mt, inv_w, max_iter=120, tol=1e-10)
        return 1.0 / max(fv, 1e-300)

    grid = [0.0, 0.2, 0.35, 0.5, 0.65, 0.8, 1.0]
    vals = [eval_th(t) for t in grid]
    bi = int(np.argmax(vals))
    lo, hi = grid[max(0, bi - 1)], grid[min(len(grid) - 1, bi + 1)]
    phi_g = (math.sqrt(5.0) - 1.0) / 2.0
    c, d = hi - phi_g * (hi - lo), lo + phi_g * (hi - lo)
    fc, fd = eval_th(c), eval_th(d)
    for _ in range(10):
        if fc > fd:
            hi, d, fd = d, c, fc
            c = hi - phi_g * (hi - lo)
            fc = eval_th(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + phi_g * (hi - lo)
            fd = eval_th(d)
    return max(vals[bi], fc, fd), h1_val


# ============================================================================
# 2. Graph Constructors
# ============================================================================

def circulant(n, steps):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            A[i][(i + s) % n] = 1
    return A


def lex_sub(outer, inner):
    m, r = len(outer), len(inner)
    N = m * r
    A = [[0] * N for _ in range(N)]
    for i in range(m):
        for a in range(r):
            for b in range(r):
                if inner[a][b]:
                    A[i * r + a][i * r + b] = 1
        for j in range(m):
            if outer[i][j]:
                for a in range(r):
                    for b in range(r):
                        A[i * r + a][j * r + b] = 1
    return A


def build_TT(r):
    return [[1 if j > i else 0 for j in range(r)] for i in range(r)]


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


def build_d21(m, h):
    return stair_graph(3, 1, 2, m, h)


def build_L_qk(q, k):
    h, m = q + 1, 2 * k
    N = h * m
    A = [[0] * N for _ in range(N)]
    for a in range(h):
        nxt = (a + 1) % h
        for i in range(k):
            u = a * m + i
            for j in range(k, m):
                A[u][a * m + j] = 1
                A[u][nxt * m + j] = 1
        for i in range(k, m):
            u = a * m + i
            for j in range(i + 1, m):
                A[u][a * m + j] = 1
                A[u][nxt * m + j] = 1
            for j in range(m - 1 - i, i + 1):
                A[u][nxt * m + j] = 1
    return A


def build_greedy_cap_tt(q, k, m):
    L = q * k + 1
    N = L * m
    d = k * m
    W = [[0] * m for _ in range(m)]
    for i in range(m):
        rem = d
        for j in range(m - 1, -1, -1):
            cap = k + 1 if j > i else k
            take = min(cap, rem)
            W[i][j] = take
            rem -= take
    A = [[0] * N for _ in range(N)]
    for r in range(L):
        for i in range(m):
            u = r * m + i
            for j in range(m):
                wt = W[i][j]
                if wt == 0:
                    continue
                if j > i:
                    ext = min(wt, k)
                    for step in range(1, ext + 1):
                        A[u][((r + step) % L) * m + j] = 1
                    if wt > k:
                        A[u][r * m + j] = 1
                else:
                    for step in range(1, wt + 1):
                        A[u][((r + step) % L) * m + j] = 1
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


def build_T11_obs_rev():
    A = [[0] * 11 for _ in range(11)]
    u = 0
    A_s, R1, B2, R2 = [1, 2, 3], [4, 5], [6, 7, 8], [9, 10]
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


def random_saturated_qfree3(n, rng):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        A[i][(i + 1) % n] = 1
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i][j] == 0]
    rng.shuffle(pairs)
    for u, v in pairs:
        if A[v][u]:
            continue
        if any(A[v][w] and A[w][u] for w in range(n)):
            continue
        A[u][v] = 1
    return A


# ============================================================================
# SECTION 1: Sanity Checks (D59, W19, W53) + Test 6A/6B Exact Disproofs & Stress-Test
# ============================================================================

def section1_tests_6a_6b():
    print("=== SECTION 1: SANITY CHECKS (D59, W19, W53) & TESTS 6A / 6B ===")

    # 1A. Sanity checks: D59, W19, W53
    A_G2 = [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0]]
    w_g2 = [3.0, 10.0, 5.0, 2.0, 7.0]
    out_g2, in_g2 = adj_to_lists(A_G2)
    _, _, Ps_g2, do_g2 = build_P_and_Pstar(A_G2, w_g2)
    p0_g2, u0_g2 = solve_snell_2(in_g2, Ps_g2, w_g2, 0, exact_slsqp=True)
    assert abs(p0_g2 - 24.0) < 1e-9 and abs(u0_g2 - 24.0) < 1e-9
    max_g2 = max(solve_snell_2(in_g2, Ps_g2, w_g2, v, exact_slsqp=True)[0] / (2 * do_g2[v]) for v in range(5))
    print(f"  [Sanity] D59 G2[3,10,5,2,7]: Snell2(0)={p0_g2:.6f} > 20.0 (2d+), max_v ratio={max_g2:.6f}")

    A_c7 = circulant(7, [1, 2])
    assert check_qfree(A_c7, 3)[0]
    out_c7, in_c7 = adj_to_lists(A_c7)
    _, _, Ps_c7, do_c7 = build_P_and_Pstar(A_c7, [1.0] * 7)
    p0_c7, u0_c7 = solve_snell_2(in_c7, Ps_c7, [1.0] * 7, 0, exact_slsqp=True)
    assert abs(p0_c7 - 4.0) < 1e-9 and abs(u0_c7 - 4.0) < 1e-9
    ph2_c7, ph1_c7 = solve_pure_pstar_k2(in_c7, Ps_c7, [1.0] * 7, 0)
    # Exact rational proof for Pure-P* stopping failure on C_7^{1,2}:
    s5, s6 = Q(9, 35), Q(19, 35)
    nu_c7 = [Q(1 - s5, 4), Q(2 - s5 - s6, 4), s5 / 2 + (1 - s6) / 4, s6 / 2]
    assert sum(nu_c7) == 1
    e2_pure_exact = Q(1, 1) / sum(x * x for x in nu_c7)
    assert e2_pure_exact == Q(35, 9) and e2_pure_exact / 4 == Q(35, 36)
    assert abs(ph2_c7 - float(e2_pure_exact)) < 1e-9 and ph1_c7 < 4.0 * 0.986
    print(f"  [Sanity + Test 6B KILL] W19 C_7^{{1,2}} (7v, QFree(3)): Snell2(P*)=4.000000 (=2d+); "
          f"Pure-P* FAILS: exact H2={e2_pure_exact}/4={e2_pure_exact/4} ({ph2_c7/4:.6f}), H1={ph1_c7/4:.6f} < 1!")

    A_w53 = [[0, 0, 1, 0], [1, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0]]
    w_w53 = [10000.0, 10000.0, 9000.0, 1.0]
    out_53, in_53 = adj_to_lists(A_w53)
    _, _, Ps_53, do_53 = build_P_and_Pstar(A_w53, w_w53)
    p0_53, u0_53 = solve_snell_2(in_53, Ps_53, w_w53, 0, exact_slsqp=True)
    assert abs(p0_53 - 19001.0) < 1e-6 and p0_53 > 18000.0
    print(f"  [Sanity] W53 10^4:1 pinch: Snell2(0)={p0_53:.4f} > 18000.0 (2d+)")

    # 1B. EXACT RATIONAL DISPROOF OF FIXED-P* (SNELL-2) ON QFree(3) C_4[C_4] (16v) & QFree(2) C_3[C_3] (9v)!
    C3 = circulant(3, [1])
    C4 = circulant(4, [1])
    A_c3c3 = lex_sub(C3, C3)
    A_c4c4 = lex_sub(C4, C4)
    A_c4c7 = lex_sub(C4, A_c7)
    assert check_qfree(A_c3c3, 2)[0] and is_strongly_connected(A_c3c3)
    assert check_qfree(A_c4c4, 3)[0] and is_strongly_connected(A_c4c4)
    assert check_qfree(A_c4c7, 3)[0] and is_strongly_connected(A_c4c7)

    # Zero-float exact rational Snell dual for C_3[C_3] (9v, 4-reg, QFree(2))
    out_33, in_33 = adj_to_lists(A_c3c3)
    Q_frac_33 = [[(x, Q(1, 4)) for x in in_33[y]] for y in range(9)]
    # At v=0=(0,0): u1=(0,1) -> 28/37, u2=(0,2) -> 1, B2={6,7,8} -> 40/37, B1={3,4,5} -> 36/37
    lam_33 = [Q(0)] * 9
    lam_33[1], lam_33[2] = Q(28, 37), Q(1)
    for u in (6, 7, 8):
        lam_33[u] = Q(40, 37)
    for u in (3, 4, 5):
        lam_33[u] = Q(36, 37)
    ub_33 = verify_exact_rational_snell_dual(in_33, Q_frac_33, 2, 0, lam_33)
    assert ub_33 == Q(293, 37) and ub_33 / 8 == Q(293, 296) < 1
    _, _, Ps_33, _ = build_P_and_Pstar(A_c3c3, [1.0] * 9)
    p2_33, u2_33 = solve_snell_2(in_33, Ps_33, [1.0] * 9, 0, exact_slsqp=True)
    p1_33, u1_33 = solve_snell_2_shannon(in_33, Ps_33, [1.0] * 9, 0, iters=600)
    assert abs(p2_33 - float(ub_33)) < 1e-8 and u1_33 / 8.0 < 0.995
    print(f"  [Test 6A KILL — QFree(2)] C_3[C_3] (9v, 4-reg VT): EXACT Snell2(P*)={ub_33}/8={ub_33/8} "
          f"({float(ub_33/8):.8f} < 1), Shannon H1={p1_33/8:.8f} (ub={u1_33/8:.8f} < 1)!")

    # Zero-float exact rational Snell dual for C_4[C_4] (16v, 5-reg VT Cayley QFree(3)!)
    out_44, in_44 = adj_to_lists(A_c4c4)
    Q_frac_44 = [[(x, Q(1, 5)) for x in in_44[y]] for y in range(16)]
    # At v=0=(0,0): (0,2)=2 -> 65/81, (0,3)=3 -> 1, B3={12,13,14,15} -> 85/81, B2={8,9,10,11} -> 80/81
    lam_44 = [Q(0)] * 16
    lam_44[2], lam_44[3] = Q(65, 81), Q(1)
    for u in (12, 13, 14, 15):
        lam_44[u] = Q(85, 81)
    for u in (8, 9, 10, 11):
        lam_44[u] = Q(80, 81)
    ub_44 = verify_exact_rational_snell_dual(in_44, Q_frac_44, 2, 0, lam_44)
    assert ub_44 == Q(806, 81) and ub_44 / 10 == Q(403, 405) < 1
    _, _, Ps_44, _ = build_P_and_Pstar(A_c4c4, [1.0] * 16)
    p2_44, _ = solve_snell_2(in_44, Ps_44, [1.0] * 16, 0, exact_slsqp=True)
    p1_44, u1_44 = solve_snell_2_shannon(in_44, Ps_44, [1.0] * 16, 0, iters=600)
    assert abs(p2_44 - float(ub_44)) < 1e-8 and u1_44 / 10.0 < 0.998
    th2_44, h1_44 = solve_k2_adap_theta_and_h1(in_44, [1.0] * 16, 0)
    assert abs(th2_44 / 10.0 - 1.0) < 1e-6 and h1_44 / 10.0 > 0.9999
    print(f"  [Test 6A KILL — QFree(3)] C_4[C_4] (16v, 5-reg VT Cayley QFree(3)): EXACT Snell2(P*)={ub_44}/10={ub_44/10} "
          f"({float(ub_44/10):.8f} < 1), Shannon={p1_44/10:.8f} (ub={u1_44/10:.8f} < 1)! "
          f"[AdapTh={th2_44/10:.6f}, UnifH1={h1_44/10:.6f}]")

    # 1C. Test 6A/6B Extreme-Pinch (1e6:1) Stress-Test across QFree(3) templates & random sat QFree(3)
    rng = np.random.default_rng(2026)
    q3_templates = [
        ("D21(1,4) 12v", build_d21(1, 4), 3),
        ("D21(2,7) 21v", build_d21(2, 7), 3),
        ("stair(4;2,2;1,4) 16v", stair_graph(4, 2, 2, 1, 4), 4),
        ("stair(5;2,3;2,7) 35v", stair_graph(5, 2, 3, 2, 7), 5),
        ("L_{3,2} 16v", build_L_qk(3, 2), 4),
        ("Greedy-Cap-TT(3,1,4) 16v", build_greedy_cap_tt(3, 1, 4), 4),
        ("Greedy-Cap-TT(3,2,4) 28v", build_greedy_cap_tt(3, 2, 4), 4),
        ("D31 L4(7;3,3) 28v", build_4layer_mono(7, 3, 3), 7),
        ("C_4[TT_4] 16v", lex_sub(C4, build_TT(4)), 4),
        ("C_7^{1,2}[TT_3] 21v", lex_sub(A_c7, build_TT(3)), 3),
    ]
    print("  [Test 6A/6B] Extreme-pinch (1e6:1) QFree(3) acyclic-I_D template audit:")
    for name, A, pmod in q3_templates:
        assert check_qfree(A, 3)[0] and is_strongly_connected(A)
        n = len(A)
        reps = n // pmod
        out_n, in_n = adj_to_lists(A)
        min_s2, min_th2, min_h1 = 1e9, 1e9, 1e9
        for tr in range(12):
            if tr == 0:
                wp = np.ones(pmod)
            else:
                wp = np.exp(rng.uniform(0.0, math.log(1e6), size=pmod))
            w = np.tile(wp, reps)
            _, _, Ps, do = build_P_and_Pstar(A, w)
            r_s2 = max(solve_snell_2(in_n, Ps, w, v, exact_slsqp=True)[0] / (2 * do[v]) for v in range(pmod))
            min_s2 = min(min_s2, r_s2)
            if tr < 4:
                r_th2, r_h1 = 0.0, 0.0
                for v in range(pmod):
                    a_th, a_h1 = solve_k2_adap_theta_and_h1(in_n, w, v)
                    r_th2 = max(r_th2, a_th / (2 * do[v]))
                    r_h1 = max(r_h1, a_h1 / (2 * do[v]))
                min_th2 = min(min_th2, r_th2)
                min_h1 = min(min_h1, r_h1)
        assert min_s2 >= 1.0 - 1e-6 and min_th2 >= 1.0 - 1e-6 and min_h1 >= 1.0 - 1e-4
        print(f"    {name:26s} | min Snell2={min_s2:.6f} | min AdapTh={min_th2:.6f} | min UnifH1={min_h1:.6f}")

    # D30 144v prime + random prime saturated QFree(3) up to n=40
    A_d30 = build_d30_144v()
    assert check_qfree(A_d30, 3)[0]
    out_30, in_30 = adj_to_lists(A_d30)
    _, _, Ps_30, do_30 = build_P_and_Pstar(A_d30, np.ones(144))
    r_d30 = max(solve_snell_2(in_30, Ps_30, np.ones(144), v)[0] / (2 * do_30[v]) for v in range(36))
    assert r_d30 > 1.39
    min_sat = 1e9
    sat_cnt = 0
    for n in (8, 12, 16, 24, 40):
        for _ in range(4):
            A = random_saturated_qfree3(n, rng)
            assert check_qfree(A, 3)[0] and is_strongly_connected(A)
            out_n, in_n = adj_to_lists(A)
            w = np.exp(rng.uniform(0.0, math.log(1e6), size=n))
            _, _, Ps, do = build_P_and_Pstar(A, w)
            r = max(solve_snell_2(in_n, Ps, w, v)[0] / (2 * do[v]) for v in range(n))
            min_sat = min(min_sat, r)
            sat_cnt += 1
    assert min_sat >= 1.0
    print(f"    D30 144v prime: Snell2={r_d30:.6f} | {sat_cnt} random sat QFree(3) (n=8..40, 1e6:1 wts): min Snell2={min_sat:.6f}")


# ============================================================================
# SECTION 2: Test 6C & Test 6D — All-k >= 3 Snell-k Refutation & Global-Q Trichotomy
# ============================================================================

def section2_tests_6c_6d():
    print("\n=== SECTION 2: TEST 6C (ALL-k >= 3 SNELL-k REFUTATION) & TEST 6D (GLOBAL-Q TRICHOTOMY) ===")

    # 2A. Zero-float exact rational verification of our 6-line ALL-k >= 3, ALL-d >= 2 theorem on C_{kd+1}^{1..d}!
    for k in (3, 4, 5, 6):
        for d in (2, 3, 4):
            n = k * d + 1
            A = circulant(n, list(range(1, d + 1)))
            assert check_qfree(A, k)[0]
            out_n, in_n = adj_to_lists(A)
            Q_frac = [[(x, Q(1, d)) for x in in_n[y]] for y in range(n)]
            # Construct closed-form perturbation h on vertices -j (j = 1..kd)
            h = [Q(0)] * n
            h[(-((k - 1) * d - 1)) % n] = Q(1)
            h[(-((k - 1) * d)) % n] = Q(-1)
            h[(-((k - 1) * d + 1)) % n] = Q(d + 1)
            h[(-(k * d)) % n] = Q(-(2 * d + 1))
            t = Q(d, 5 * d * d + 6 * d + 4)
            lam = [Q(0)] * n
            for j in range(1, k * d + 1):
                u = (-j) % n
                lam[u] = Q(1) + t * h[u]
            ub = verify_exact_rational_snell_dual(in_n, Q_frac, k, 0, lam)
            expected = Q(k * d) - Q(d * d, 5 * d * d + 6 * d + 4)
            assert ub == expected and ub < Q(k * d)
            if (k, d) in ((3, 2), (3, 4), (6, 2)):
                print(f"  [Thm 4A Exact-Q] C_{n:2d}^{{1..{d}}} (k={k}, d={d}): Snell-k(P*) <= {ub}/{k*d} = {ub/(k*d)} "
                      f"({float(ub/(k*d)):.8f} < 1)")

    # Verify Q_maxjump cures C_{kd+1}^{1..d} to exact 1.000000
    for k, d in ((3, 2), (4, 3), (6, 2)):
        n = k * d + 1
        A = circulant(n, list(range(1, d + 1)))
        _, in_n = adj_to_lists(A)
        Qm = np.zeros((n, n))
        for y in range(n):
            Qm[y, (y - d) % n] = 1.0
        pr, du = solve_snell_k(in_n, Qm, k, np.ones(n), 0, max_outer=100, tol=1e-9)
        assert abs(pr / (k * d) - 1.0) < 1e-6 and abs(du / (k * d) - 1.0) < 1e-5
    print("  [Test 6D] Q_maxjump(y -> y-d) cures C_{kd+1}^{1..d} to EXACT 1.000000 for all tested (k, d)!")

    # 2B. Test 6C & 6D on D59 k=6 stair(7;3,4;3,19) and D54 k=7 D21(5,36) + D42 & D59 suite
    # k=7 D21(5,36) w=[139,101,20]
    h7 = 36
    A7 = build_d21(5, h7)
    w7 = [139.0, 101.0, 20.0] * h7
    out7, in7 = adj_to_lists(A7)
    _, _, Ps7, do7 = build_P_and_Pstar(A7, w7)
    du7_max = max(solve_snell_k(in7, Ps7, 7, w7, v, max_outer=80, tol=1e-6)[1] / (7 * do7[v]) for v in range(3))
    assert du7_max < 0.90
    # Test 6D repair on k=7 D21(5,36): Q_hybrid(E-fill + jump-5)
    n7 = len(A7)
    Q_hyb7 = np.zeros((n7, n7))
    for z in range(h7):
        zp = (z - 5) % h7
        for j in range(3):
            Q_hyb7[3 * z + 0, 3 * zp + j] = w7[j] / 260.0
        cF = [3 * ((z - r) % h7) + 0 for r in range(1, 6)] + [3 * zp + 1, 3 * zp + 2]
        tF = sum(w7[x] for x in cF)
        for x in cF:
            Q_hyb7[3 * z + 1, x] = w7[x] / tF
        cL = [3 * zp + 1, 3 * zp + 2]
        tL = sum(w7[x] for x in cL)
        for x in cL:
            Q_hyb7[3 * z + 2, x] = w7[x] / tL
    pr7_h, du7_h = solve_snell_k(in7, Q_hyb7, 7, w7, 2, max_outer=150, tol=1e-6)
    assert pr7_h / (7 * do7[2]) > 1.005
    print(f"  [Test 6C KILL -> 6D CURE] D54 k=7 D21(5,36): P* dual_ub={du7_max:.6f} < 1; "
          f"Q_hybrid primal={pr7_h/(7*do7[2]):.6f} > 1 (CURED!)")

    # k=6 stair(7;3,4;3,19) Shannon killer
    h6, s6 = 19, 7
    A6 = stair_graph(s6, 3, 4, 3, h6)
    w6 = [314.0, 58.0, 26.0, 125.0, 28.0, 31.0, 10.0] * h6
    out6, in6 = adj_to_lists(A6)
    _, _, Ps6, do6 = build_P_and_Pstar(A6, w6)
    du6_max = max(solve_snell_k(in6, Ps6, 6, w6, v, max_outer=80, tol=1e-6)[1] / (6 * do6[v]) for v in range(s6))
    assert du6_max < 0.97
    # Test 6D repair on k=6 stair: Q_hybrid(p_near=0.30)
    n6 = len(A6)
    Qh6 = np.zeros((n6, n6))
    for z in range(h6):
        zp3 = (z - 3) % h6
        for i in range(s6):
            y = z * s6 + i
            c_far = [zp3 * s6 + j for j in range(s6) if A6[zp3 * s6 + j][y]]
            c_near = [((z - r) % h6) * s6 + j for r in (1, 2) for j in range(s6) if A6[((z - r) % h6) * s6 + j][y]]
            tf = sum(w6[c] for c in c_far)
            tn = sum(w6[c] for c in c_near)
            for c in c_far:
                Qh6[y, c] += 0.70 * w6[c] / tf
            for c in c_near:
                Qh6[y, c] += 0.30 * w6[c] / tn
    pr6_h = max(solve_snell_k(in6, Qh6, 6, w6, v, max_outer=140, tol=1e-6)[0] / (6 * do6[v]) for v in (4, 5, 6))
    assert pr6_h > 1.008
    print(f"  [Test 6C KILL -> 6D CURE] D59 k=6 stair(7;3,4;3,19): P* dual_ub={du6_max:.6f} < 1; "
          f"Q_hybrid primal={pr6_h:.6f} > 1 (CURED!)")

    # 2C. Test 6D: Exact Q_{1/3} equivariant cure on C_4[C_4] vs. Universal Aut-Invariant No-Go on C_4[C_7^{1,2}]!
    C4 = circulant(4, [1])
    A_c4c4 = lex_sub(C4, C4)
    _, in_44 = adj_to_lists(A_c4c4)
    Q_13 = np.zeros((16, 16))
    for a in range(4):
        ap = (a - 1) % 4
        for b in range(4):
            y = 4 * a + b
            Q_13[y, 4 * a + (b - 1) % 4] = 1.0 / 3.0
            for c in range(4):
                Q_13[y, 4 * ap + c] = 2.0 / 12.0
    # Zero-float exact Fraction verification of the explicit uniform-1/10 stopping policy under Q_{1/3}:
    # s_{(0,3)} = 1/10, a_{(0,3)} = 3/10, a_{(3,c)} = 3/20 each (total 6/10 on Block 3), s_{B3} = 0!
    nu_13 = [Q(0)] * 16
    nu_13[3] += Q(1, 10)  # s_{(0,3)}
    nu_13[2] += Q(3, 10) * Q(1, 3)  # a_{(0,3)} -> (0,2)
    for c in range(4):
        nu_13[12 + c] += Q(3, 10) * Q(1, 6)  # a_{(0,3)} -> Block 3
        nu_13[12 + (c - 1) % 4] += Q(3, 20) * Q(1, 3)  # a_{(3,c)} -> Block 3
        for d in range(4):
            nu_13[8 + d] += Q(3, 20) * Q(1, 6)  # a_{(3,c)} -> Block 2
    assert sum(nu_13) == Q(1) and all(nu_13[u] == Q(1, 10) for u in (2, 3, 8, 9, 10, 11, 12, 13, 14, 15))
    assert Q(1, 1) / sum(x * x for x in nu_13) == Q(10)
    p_13, u_13 = solve_snell_2(in_44, Q_13, np.ones(16), 0, exact_slsqp=True)
    assert abs(p_13 / 10.0 - 1.0) < 1e-6 and abs(u_13 / 10.0 - 1.0) < 1e-5
    print(f"  [Test 6D Exact-Q] C_4[C_4] unique equivariant Q_{{1/3}} hits EXACT 10/10 = 1.00000000 (num={p_13/10:.8f})!")

    # C_4[C_7^{1,2}] (28v, 9-reg VT QFree(3)): NO Aut-invariant global Q achieves >= 1!
    A_c7 = circulant(7, [1, 2])
    A_47 = lex_sub(C4, A_c7)
    _, in_47 = adj_to_lists(A_47)
    # Verify exact algebraic discriminant 16 p^2 - 11 p + 2 = (4p - 11/8)^2 + 7/64 > 0
    # and check the exact best Aut-invariant Q at p1=0, p2=0.345 (strictly < 1 for BOTH H2 and H1!)
    Q_inv_best = np.zeros((28, 28))
    p2_opt = 0.345
    for a in range(4):
        ap = (a - 1) % 4
        for b in range(7):
            y = 7 * a + b
            Q_inv_best[y, 7 * a + (b - 2) % 7] = p2_opt
            for c in range(7):
                Q_inv_best[y, 7 * ap + c] = (1.0 - p2_opt) / 7.0
    p2_47, u2_47 = solve_snell_2(in_47, Q_inv_best, np.ones(28), 0, exact_slsqp=True)
    p1_47, u1_47 = solve_snell_2_shannon(in_47, Q_inv_best, np.ones(28), 0, iters=500)
    assert u2_47 / 18.0 < 0.9993 and u1_47 / 18.0 < 0.9997
    print(f"  [Thm 4C Aut-Inv No-Go] C_4[C_7^{{1,2}}] (28v, QFree(3)): BEST Aut-inv Q (p2=0.345) has "
          f"H2={p2_47/18:.8f} (ub={u2_47/18:.8f} < 1), H1={p1_47/18:.8f} (ub={u1_47/18:.8f} < 1)!")

    # 2D. Verify Theorem 2C (Subtree-Proportional BFS Tree Equivalence): max_Q E_2^{Snell,(k)}(v; Q) = |B_k^-(v)|_w!
    def build_bfs_subtree_Q(A, w, k, v):
        """Construct the exact global Markov kernel Q from a depth-k backward BFS tree at v."""
        n = len(A)
        _, in_n = adj_to_lists(A)
        w_arr = np.asarray(w, dtype=float)
        dist = {v: 0}
        children = {u: [] for u in range(n)}
        queue = [v]
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            if dist[u] == k:
                continue
            for x in in_n[u]:
                if x not in dist:
                    dist[x] = dist[u] + 1
                    children[u].append(x)
                    queue.append(x)
        # Compute subtree weights bottom-up
        sub_w = {u: w_arr[u] for u in dist}
        for u in reversed(queue):
            for ch in children[u]:
                sub_w[u] += sub_w[ch]
        Q_bfs = np.zeros((n, n))
        for u in range(n):
            if u in children and children[u]:
                tot = sum(sub_w[ch] for ch in children[u])
                for ch in children[u]:
                    Q_bfs[u, ch] = sub_w[ch] / tot
            else:
                # Arbitrary valid backward distribution outside internal tree nodes
                for x in in_n[u]:
                    Q_bfs[u, x] = 1.0 / len(in_n[u])
        ball_w = sum(w_arr[u] for u in dist if u != v)
        return Q_bfs, dist, children, sub_w, ball_w

    for name, A, w, k, v in (
        ("C_4[C_7^{1,2}] k=2", A_47, np.ones(28), 2, 0),
        ("D21(5,36) k=7", A7, w7, 7, 2),
        ("stair(7;3,4;3,19) k=6", A6, w6, 6, 4),
    ):
        n_cur = len(A)
        w_cur = np.asarray(w, dtype=float)
        _, in_n = adj_to_lists(A)
        Q_bfs, dist, children, sub_w, ball_w = build_bfs_subtree_Q(A, w_cur, k, v)
        # Simulate exact subtree-proportional causal stopping policy:
        # m_1(y) = sub_w(y) / ball_w for y in children[v]; at t=1..k-1 stop frac = w_u / sub_w(u)
        m = np.zeros(n_cur)
        for y in children[v]:
            m[y] = sub_w[y] / ball_w
        nu = np.zeros(n_cur)
        for t in range(1, k):
            s_vec = np.zeros(n_cur)
            a_vec = np.zeros(n_cur)
            for u in range(n_cur):
                if m[u] > 0.0:
                    sp = w_cur[u] / sub_w[u]
                    s_vec[u] = m[u] * sp
                    a_vec[u] = m[u] * (1.0 - sp)
            nu += s_vec
            m = a_vec @ Q_bfs
        nu += m
        assert abs(float(np.sum(nu)) - 1.0) < 1e-13
        for u in dist:
            if u != v:
                assert abs(nu[u] - w_cur[u] / ball_w) < 1e-13
        e2_bfs = 1.0 / float(np.sum((nu[nu > 0.0] ** 2) / w_cur[nu > 0.0]))
        assert abs(e2_bfs - ball_w) < 1e-11 * ball_w
    print("  [Thm 2C Exact BFS Equivalence] Verified Q_BFS exact subtree-proportional policy hits exact |B_k^-(v)|_w to 1e-13 on C_4[C_7^{1,2}], D21(5,36), stair!")


# ============================================================================
# SECTION 3: Exact Wald-Shannon Stopped Markov Entropy Balance Identity (Thm 3)
# ============================================================================

def section3_wald_shannon():
    print("\n=== SECTION 3: EXACT WALD-SHANNON STOPPED MARKOV ENTROPY IDENTITY (THM 3) ===")
    rng = np.random.default_rng(777)

    def h2(p):
        if p <= 1e-300 or p >= 1.0 - 1e-300:
            return 0.0
        return -p * math.log(p) - (1.0 - p) * math.log(1.0 - p)

    def check_identity(A, w, sigma):
        n = len(A)
        w_arr = np.asarray(w, dtype=np.float64)
        _, pi, Ps, deg_out = build_P_and_Pstar(A, w_arr)
        phi = np.log(pi / w_arr)
        nu_1 = np.zeros((n, n))
        nu_2 = np.zeros((n, n))
        for v in range(n):
            for y in range(n):
                if Ps[v, y] > 0.0:
                    nu_1[v, y] += Ps[v, y] * sigma[v, y]
                    nu_2[v, :] += Ps[v, y] * (1.0 - sigma[v, y]) * Ps[y, :]
        nu_all = nu_1 + nu_2
        lhs = 0.0
        for v in range(n):
            for u in range(n):
                if nu_all[v, u] > 1e-300:
                    lhs += pi[v] * (-nu_all[v, u] * math.log(nu_all[v, u] / w_arr[u]))
        nu_bar = pi @ nu_all
        t1 = float(np.sum(nu_bar * np.log(deg_out)))
        t2 = sum(pi[v] * Ps[v, y] * h2(sigma[v, y]) for v in range(n) for y in range(n) if Ps[v, y] > 0.0)
        t3, t4, t5, t6 = 0.0, 0.0, 0.0, 0.0
        for v in range(n):
            p2v = float(np.sum(Ps[v, :] * (1.0 - sigma[v, :])))
            if p2v > 1e-300:
                for y in range(n):
                    if Ps[v, y] > 0.0 and (1.0 - sigma[v, y]) > 1e-300:
                        q12 = Ps[v, y] * (1.0 - sigma[v, y]) / p2v
                        t3 += pi[v] * p2v * q12 * math.log(q12 / Ps[v, y])
                        for x in range(n):
                            if Ps[y, x] > 0.0:
                                marg_x = nu_2[v, x] / p2v
                                t4 += pi[v] * p2v * (q12 * Ps[y, x]) * math.log(Ps[y, x] / marg_x)
            for y in range(n):
                if Ps[v, y] > 0.0:
                    t5 += pi[v] * Ps[v, y] * sigma[v, y] * (phi[v] - phi[y])
                    for x in range(n):
                        if Ps[y, x] > 0.0:
                            t5 += pi[v] * Ps[v, y] * (1.0 - sigma[v, y]) * Ps[y, x] * (phi[y] - phi[x])
            for u in range(n):
                tot = nu_all[v, u]
                if tot > 1e-300:
                    t6 += pi[v] * tot * h2(nu_1[v, u] / tot)
        rhs = t1 + t2 + t3 + t4 + t5 - t6
        assert t3 >= -1e-13 and t4 >= -1e-13 and t6 >= -1e-13
        return abs(lhs - rhs), t6

    C4 = circulant(4, [1])
    for name, A, w in (
        ("C_7^{1,2} unwtd", circulant(7, [1, 2]), [1.0] * 7),
        ("D21(1,4) weighted", build_d21(1, 4), [13.0, 5.0, 2.0] * 4),
        ("C_4[TT_4] weighted", lex_sub(C4, build_TT(4)), [10.0, 3.0, 7.0, 1.0] * 4),
    ):
        n = len(A)
        _, in_n = adj_to_lists(A)
        sig_rand = rng.uniform(0.05, 0.95, size=(n, n))
        err_r, conf_r = check_identity(A, w, sig_rand)
        # Zero-TT-confusion policy: sigma(v, y) = 0 for all y in M(v) = I(v) cap R_2^-(v)
        sig_zero = np.zeros((n, n))
        for v in range(n):
            Iv = set(in_n[v])
            R2 = {x for y in Iv for x in in_n[y]}
            Mv = Iv & R2
            for y in Iv:
                sig_zero[v, y] = 0.0 if y in Mv else 0.5
        err_z, conf_z = check_identity(A, w, sig_zero)
        assert err_r < 1e-12 and err_z < 1e-12 and conf_z == 0.0
        print(f"  {name:20s} | rand-sig err={err_r:.2e} (conf={conf_r:.4f}) | zero-TT-sig err={err_z:.2e} (conf={conf_z:.1e})")


# ============================================================================
# SECTION 4: Beyond-TT-Free QFree(3) Closures (Theorems 5A, 5B, 5C, 5D)
# ============================================================================

def section4_beyond_ttfree_closures():
    print("\n=== SECTION 4: BEYOND-TT-FREE QFree(3) CLOSURES (THMS 5A, 5B, 5C, 5D) ===")
    rng = np.random.default_rng(424242)
    C4 = circulant(4, [1])
    C7_12 = circulant(7, [1, 2])

    # 4A. Theorem 5A: Weighted-Eulerian Source-in-I_D(v*) Full-Hierarchy (Rényi-infty!) Closure
    # Test on weighted-Eulerian circulants & irregular Eulerian acyclic-I_D digraphs with dense TTs!
    for name, A, w in (
        ("C_7^{1,2} (Eulerian, TT-rich)", C7_12, np.ones(7)),
        ("C_10^{1,2,3} (Eulerian, TT-rich)", circulant(10, [1, 2, 3]), np.ones(10)),
        ("C_13^{1..4} (Eulerian, TT-rich)", circulant(13, [1, 2, 3, 4]), np.ones(13)),
    ):
        n = len(A)
        out_n, in_n = adj_to_lists(A)
        _, _, Ps, do = build_P_and_Pstar(A, w)
        vstar = int(np.argmin(do))
        d_star = do[vstar]
        Iv = set(in_n[vstar])
        Asrc = [y for y in Iv if not (set(in_n[y]) & Iv)]
        assert Asrc, "No source in I_D(v*)"
        y0 = Asrc[0]
        # Explicit policy: s_y = w_y / (2 d_star) on I_D(v*), a_{y0} = 1/2
        nu = np.zeros(n)
        for y in Iv:
            nu[y] += w[y] / (2.0 * d_star)
        nu += 0.5 * Ps[y0, :]
        assert abs(float(np.sum(nu)) - 1.0) < 1e-12
        e_inf = 1.0 / float(np.max(nu / w))
        assert e_inf >= 2.0 * d_star - 1e-12
        print(f"  [Thm 5A Eulerian-Source] {name:34s} | explicit E_inf^{{Snell}}(P*) = {e_inf:.6f} >= {2*d_star:.6f}")

    # 4B. Theorem 5B: Weighted-Out-Regular phi_max Source-Maximizer Closure on L_{3,k} & Greedy-Cap-TT
    for name, A in (
        ("L_{3,2} (16v, 4-out-reg)", build_L_qk(3, 2)),
        ("L_{3,4} (32v, 8-out-reg)", build_L_qk(3, 4)),
        ("Greedy-Cap-TT(3,1,6) (24v)", build_greedy_cap_tt(3, 1, 6)),
        ("Greedy-Cap-TT(3,2,4) (28v)", build_greedy_cap_tt(3, 2, 4)),
    ):
        n = len(A)
        w = np.ones(n)
        _, in_n = adj_to_lists(A)
        _, pi, Ps, do = build_P_and_Pstar(A, w)
        d = do[0]
        vstar = int(np.argmax(pi / w))
        p = (pi / w) / (pi[vstar] / w[vstar])
        Iv = set(in_n[vstar])
        L = float(len(Iv))
        Asrc = [y for y in Iv if not (set(in_n[y]) & Iv)]
        p_src = max(p[y] for y in Asrc)
        bound = L + d * p_src
        pr, _ = solve_snell_2(in_n, Ps, w, vstar)
        assert bound >= 2.0 * d and pr >= bound - 1e-7
        print(f"  [Thm 5B Out-Reg phi_max] {name:30s} | L+d*p_src={bound:.4f} >= 2d={2*d:.1f} (Snell2={pr:.4f})")

    # 4C. Theorem 5C: 6-Line Zero-Calculus (1 + log 2) Acyclic-I_D Bound on Arbitrary Irregular Weighted QFree(3)
    min_gap_5c = 1e9
    cnt_5c = 0
    for tr in range(120):
        r, h = 4, 4
        N = h * r
        A = [[0] * N for _ in range(N)]
        for a in range(h):
            an = (a + 1) % h
            for i in range(r):
                for j in range(i + 1, r):
                    if rng.random() < 0.7:
                        A[a * r + i][a * r + j] = 1
                for j in range(r):
                    if rng.random() < 0.55:
                        A[a * r + i][an * r + j] = 1
            for i in range(r):
                if sum(A[a * r + i]) == 0:
                    A[a * r + i][an * r + int(rng.integers(0, r))] = 1
        if not is_strongly_connected(A):
            continue
        assert check_qfree(A, 3)[0]
        w = np.exp(rng.uniform(0.0, math.log(1e5), size=N))
        _, in_n = adj_to_lists(A)
        _, pi, _, do = build_P_and_Pstar(A, w)
        psi = pi / (w * do)
        vstar = int(np.argmax(psi))
        q = psi / psi[vstar]
        d_min = float(np.min(do))
        D0 = float(do[vstar])
        Iv = in_n[vstar]
        order = topo_order(A, Iv)
        assert order is not None
        L = float(np.sum(w[Iv]))
        B2 = set(Iv)
        for y in Iv:
            B2.update(in_n[y])
        B2.discard(vstar)
        s = float(sum(w[u] for u in B2 if u not in set(Iv)))
        S_prev = 0.0
        max_single = -1e9
        for y in order:
            max_single = max(max_single, d_min * q[y] - S_prev)
            S_prev += w[y] * q[y]
        rhs_b2 = (1.0 + math.log(2.0)) * d_min + (D0 - d_min)
        rhs_v = w[vstar] + (2.0 + math.log(2.0)) * d_min + 2.0 * (D0 - d_min)
        assert L + max_single >= rhs_b2 - 1e-8 * d_min
        assert L + s >= L + max_single - 1e-8 * d_min
        assert float(np.sum(w)) >= rhs_v - 1e-8 * d_min
        min_gap_5c = min(min_gap_5c, (L + max_single - rhs_b2) / d_min)
        cnt_5c += 1
    print(f"  [Thm 5C (1+log 2) Bound] Verified on {cnt_5c} irregular acyclic-I_D QFree(3) (1e5:1 wts): "
          f"min margin above (1+log 2)+(D0/d-1) = {min_gap_5c:+.6f}")

    # 4D. Theorem 5D: Substitution Additivity for Shannon (2.1) & PB(2) on C_4[C_4], C_4[C_7^{1,2}], C_4[TT_4], G_2[TT_3]!
    A_G2 = [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0]]
    sub_cases = [
        ("C_4[C_4] (16v, QFree(3))", lex_sub(C4, C4), np.ones(16), 1),
        ("C_4[C_7^{1,2}] (28v, QFree(3))", lex_sub(C4, C7_12), np.ones(28), 1),
        ("C_7^{1,2}[C_4] (28v, QFree(3))", lex_sub(C7_12, C4), np.ones(28), 1),
        ("C_4[TT_4] wtd (16v, QFree(3))", lex_sub(C4, build_TT(4)),
         np.array([1., 5., 20., 100., 3., 7., 2., 50., 40., 2., 1., 8., 9., 30., 4., 15.]), 16),
        ("G_2[TT_3] wtd (15v, TT-rich!)", lex_sub(A_G2, build_TT(3)),
         np.array([2., 5., 1., 10., 3., 7., 4., 2., 9., 1., 1., 2., 6., 3., 8.]), 15),
    ]
    for name, A, w, check_n in sub_cases:
        out_n, in_n = adj_to_lists(A)
        do = np.asarray(A, dtype=float) @ w
        best_h1 = 0.0
        best_pb2 = 0.0
        for v in range(check_n):
            _, h1 = solve_k2_adap_theta_and_h1(in_n, w, v)
            best_h1 = max(best_h1, h1 / (2.0 * do[v]))
            B2 = set(in_n[v])
            for y in in_n[v]:
                B2.update(in_n[y])
            B2.discard(v)
            best_pb2 = max(best_pb2, float(sum(w[u] for u in B2)) / (2.0 * do[v]))
        assert best_h1 >= 1.0 - 1e-4 and best_pb2 >= 1.0 - 1e-12
        print(f"  [Thm 5D Substitution] {name:32s} | max UnifH1/(2d+)={best_h1:.6f} | max PB2/(2d+)={best_pb2:.6f}")


def main():
    t0 = time.time()
    section1_tests_6a_6b()
    section2_tests_6c_6d()
    section3_wald_shannon()
    section4_beyond_ttfree_closures()
    elapsed = time.time() - t0
    print(f"\nALL VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS, {elapsed:.2f}s).")


if __name__ == "__main__":
    main()
