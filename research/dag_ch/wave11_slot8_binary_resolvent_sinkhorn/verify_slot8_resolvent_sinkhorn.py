#!/usr/bin/env python3
"""
Wave 11 Slot 8 — Standalone Verification Suite
Track A: Binary Four-Sector Resolvent + Schur Non-Normality (Goal 3 / L09-AllQ)
Track B: Entropic Sinkhorn-Schrodinger n log n Metric Scaling & pi-Weighted Repair

Run from repository root:
  python -B -W error research/dag_ch/wave11_slot8_binary_resolvent_sinkhorn/verify_slot8_resolvent_sinkhorn.py

Zero external file I/O. Uses exact fractions.Fraction for all polynomial/Bernstein
certificates and rational obstructions, plus NumPy/SciPy (damped-Newton log-domain
Sinkhorn, complex Schur triangularization, HiGHS LP, Gauss-Kronrod quadrature).
Exits 0 with 0 warnings.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations
import math
import time
import numpy as np
from scipy.integrate import quad
from scipy.linalg import schur
from scipy.optimize import linprog

np.seterr(all="raise")


# =============================================================================
# 0. Exact Rational Polynomial & Zero-Subdivision Bernstein Arithmetic
# =============================================================================

def poly_add(p, q):
    n = max(len(p), len(q))
    out = [Fraction(0)] * n
    for i, v in enumerate(p):
        out[i] += v
    for i, v in enumerate(q):
        out[i] += v
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_pow(p, e):
    res = [Fraction(1)]
    base = p[:]
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        e >>= 1
        if e:
            base = poly_mul(base, base)
    return res


def poly_scale(c, p):
    return [c * x for x in p]


def poly_eval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def bernstein_on_interval(p, lo, hi):
    """Exact Fraction Bernstein coefficients of polynomial p(a) on [lo, hi]."""
    lin = [lo, hi - lo]
    q = [Fraction(0)]
    lp = [Fraction(1)]
    for coeff in p:
        if coeff != 0:
            q = poly_add(q, poly_scale(coeff, lp))
        lp = poly_mul(lp, lin)
    d = len(q) - 1
    if d == 0:
        return [q[0]]
    return [
        sum(q[j] * Fraction(math.comb(m, j), math.comb(d, j)) for j in range(m + 1))
        for m in range(d + 1)
    ]


def b_poly_exact(q, j):
    s = [Fraction(0)]
    for m in range(q):
        c = Fraction((-1) ** m * math.comb(j, m))
        s = poly_add(s, poly_scale(c, poly_pow([Fraction(1), Fraction(-m)], j - 2)))
    return poly_mul([Fraction(1), Fraction(-j)], s)


def c_poly_exact(q, k):
    lhs = [Fraction(0)] * (k + 3) + [Fraction((k + 1) * (k + 2))]
    if k == 0:
        lhs = poly_add(lhs, [Fraction(0), Fraction(0), Fraction(-1), Fraction(2)])
    return poly_add(lhs, poly_scale(Fraction(-1, math.factorial(k)), b_poly_exact(q, k + 3)))


def eval_B_q_3rd(q, R, a, terms=65):
    tot = 0.0
    r_pow = 1.0
    fact = 1.0
    for k in range(terms):
        j = k + 3
        s = 0.0
        for m in range(q):
            s += ((-1) ** m) * math.comb(j, m) * ((1.0 - m * a) ** (j - 2))
        bj = -(j * a - 1.0) * s
        tot += bj * r_pow / fact
        r_pow *= R
        fact *= (k + 1)
    return tot


def c0_q_float(q, a):
    if q == 3:
        return (1.0 - 2.0 * a) * (4.0 * a - 1.0 - 2.0 * a * a)
    if q == 4:
        return a * a * (4.0 * a - 1.0)
    return 0.0


# =============================================================================
# 1. Digraph Builders & Utilities
# =============================================================================

def circulant(n, steps):
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def paley(p):
    qr = {(x * x) % p for x in range(1, p)}
    A = np.zeros((p, p), dtype=np.int8)
    for i in range(p):
        for j in range(p):
            if i != j and (j - i) % p in qr:
                A[i, j] = 1
    return A


def lex_sub(outer_A, blocks):
    k = outer_A.shape[0]
    sizes = [b.shape[0] for b in blocks]
    offs = [0]
    for s in sizes:
        offs.append(offs[-1] + s)
    n = offs[-1]
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(k):
        A[offs[i]:offs[i + 1], offs[i]:offs[i + 1]] = blocks[i]
        for j in range(k):
            if outer_A[i, j]:
                A[offs[i]:offs[i + 1], offs[j]:offs[j + 1]] = 1
    return A


def blowup_unweighted(A, mults):
    offs = np.cumsum([0] + list(mults))
    N = int(offs[-1])
    B = np.zeros((N, N), dtype=np.int8)
    for i in range(A.shape[0]):
        for j in range(A.shape[0]):
            if A[i, j]:
                B[offs[i]:offs[i + 1], offs[j]:offs[j + 1]] = 1
    return B


def cd_twist(n, pairs):
    sizes = [1] * n
    for u, v, r in pairs:
        sizes[u] = sizes[v] = r
    L = np.cumsum([0] + sizes)
    A = lex_sub(circulant(n, range(1, 1 + (n - 1) // 3)),
                [np.zeros((r, r), dtype=np.int8) for r in sizes])
    for u, v, r in pairs:
        for k in range(r):
            A[L[u] + k, L[v] + k] = 0
            A[L[v] + k, L[u] + k] = 1
    return A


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


def build_d21_60v():
    m = 15
    grid = ["222222111", "222211110", "221111100", "211110000", "111000000"]
    n = 4 * m
    A = np.zeros((n, n), dtype=np.int8)
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for j in range(i + 1, m):
                A[a * m + i, a * m + j] = 1
            for j in range(m):
                A[a * m + i, b * m + j] = 1
        for row_idx, row in enumerate(grid):
            tgt = m - 1 - row_idx
            for col_idx, ch in enumerate(row):
                d = int(ch)
                if d >= 1:
                    A[a * m + col_idx, b * m + tgt] = 0
                if d == 2:
                    A[a * m + col_idx, a * m + tgt] = 0
    return A


def build_4layer_mono(m, di, de):
    A = np.zeros((4 * m, 4 * m), dtype=np.int8)
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for j in range(m):
                if 0 < j - i <= di:
                    A[a * m + i, a * m + j] = 1
                if j - i <= de:
                    A[a * m + i, b * m + j] = 1
    return A


def build_144v_prime_nodom():
    A0 = build_4layer_mono(12, 8, 5)
    m, r = 12, 3
    A = np.kron(A0, np.ones((r, r), dtype=np.int8))
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for k in range(r):
                A[(a * m + i) * r + k, (b * m + i) * r + k] = 0
    return A


def build_Wd_L(d, L):
    blocks = []
    for i in range(2 * L):
        if i % 2 == 0:
            blocks.append(np.zeros((d - 1, d - 1), dtype=np.int8))
        else:
            blocks.append(circulant(d, [1]))
    return lex_sub(circulant(2 * L, [1]), blocks)


def build_w43_sec3(k, v, r, ell, M):
    blocks = []
    for i in range(2 * ell):
        if i % 2 == 0:
            blocks.append(np.zeros((r - v, r - v), dtype=np.int8))
        else:
            blocks.append(circulant(r, range(1, v + 1)))
    inner = lex_sub(circulant(2 * ell, [1]), blocks)
    return lex_sub(circulant(M, [1]), [inner] * M)


def build_w43_sec4(k, r, d, g):
    a = d - r
    t = k * r + 1
    cur = 0
    W_idx, A_idx, Z_idx = [], [], []
    for _ in range(g):
        ws = []
        for _ in range(k + 2):
            ws.append((cur, cur + d))
            cur += d
        W_idx.append(ws)
        A_idx.append((cur, cur + a))
        cur += a
        Z_idx.append((cur, cur + t))
        cur += t
    Adj = np.zeros((cur, cur), dtype=np.int8)
    for s in range(g):
        for j in range(k + 1):
            u0, u1 = W_idx[s][j]
            v0, v1 = W_idx[s][j + 1]
            Adj[u0:u1, v0:v1] = 1
        u0, u1 = W_idx[s][k + 1]
        w0, w1 = W_idx[(s + 1) % g][0]
        a0, a1 = A_idx[s]
        z0, z1 = Z_idx[s]
        for i in range(d):
            for j in range(r):
                Adj[u0 + i, w0 + (i + j) % d] = 1
        Adj[u0:u1, a0:a1] = 1
        Adj[a0:a1, z0:z1] = 1
        for i in range(t):
            for j in range(1, r + 1):
                Adj[z0 + i, z0 + (i + j) % t] = 1
        for i in range(a):
            omitted = {(i + j) % d for j in range(t)}
            for col in range(d):
                if col not in omitted:
                    Adj[a0 + i, w0 + col] = 1
            for j in range(t):
                Adj[z0 + j, w0 + (i + j) % d] = 1
    return Adj


def build_w43_sec5(k=2, b_star=2, s_scale=1, mode="backward"):
    N = k * b_star + 1
    Aug = [[Fraction(1 if i == j else 0) for j in range(N)] + [Fraction(1 - N if i == 0 else 1)]
           for i in range(N)]
    for i in range(N):
        for j in range(1, b_star + 1):
            Aug[i][(i + j) % N] += Fraction(k)
    for col in range(N):
        piv = next(r for r in range(col, N) if Aug[r][col] != 0)
        Aug[col], Aug[piv] = Aug[piv], Aug[col]
        pv = Aug[col][col]
        Aug[col] = [v / pv for v in Aug[col]]
        for r in range(N):
            if r != col and Aug[r][col] != 0:
                f = Aug[r][col]
                Aug[r] = [Aug[r][c] - f * Aug[col][c] for c in range(N + 1)]
    sol = [Aug[i][N] for i in range(N)]
    lcm_d = 1
    for v in sol:
        lcm_d = math.lcm(lcm_d, v.denominator)
    x = [int(v * lcm_d) for v in sol]
    g_all = 0
    for xi in x:
        g_all = math.gcd(g_all, abs(xi))
    if g_all > 1:
        x = [xi // g_all for xi in x]
    D_val = 1 + max(abs(xi) for xi in x)
    L_val = max(D_val + k + 2, 2 * D_val)
    a_sizes = [s_scale * (L_val + xi) for xi in x]
    offs = [0]
    for sz in a_sizes:
        offs.append(offs[-1] + sz)
    z_idx = offs[-1]
    n = z_idx + 1
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(N):
        sz, o = a_sizes[i], offs[i]
        for u in range(sz):
            A[o + u, o + (u + 1) % sz] = 1
        for j in range(1, b_star + 1):
            t = (i + j) % N
            A[o:o + sz, offs[t]:offs[t] + a_sizes[t]] = 1
    if mode == "backward":
        for j in range(1, b_star + 1):
            src = (-j) % N
            A[offs[src]:offs[src] + a_sizes[src], z_idx] = 1
        A[z_idx, offs[0]:offs[0] + a_sizes[0]] = 1
    else:
        A[offs[0]:offs[0] + a_sizes[0], z_idx] = 1
        for j in range(1, b_star + 1):
            dst = j % N
            A[z_idx, offs[dst]:offs[dst] + a_sizes[dst]] = 1
    return A


def build_clone_non_eulerian(base_n, steps):
    """Add 1 twin of vertex 0 receiving one redirected arc (base_n - 2 -> new) to stay SC & d-out-regular."""
    base = circulant(base_n, steps)
    A = np.zeros((base_n + 1, base_n + 1), dtype=np.int8)
    A[:base_n, :base_n] = base
    for s in steps:
        A[base_n, s % base_n] = 1
    # Redirect arc from in-neighbor (base_n - steps[-1]) -> 0 to base_n
    src = (base_n - steps[-1]) % base_n
    assert A[src, 0] == 1
    A[src, 0] = 0
    A[src, base_n] = 1
    return A


def cart_prod(A, B):
    na, nb = A.shape[0], B.shape[0]
    return np.kron(A, np.eye(nb, dtype=np.int8)) + np.kron(np.eye(na, dtype=np.int8), B)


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


def shortest_path_matrix(A):
    n = A.shape[0]
    D = np.full((n, n), -1, dtype=np.int32)
    adj = [np.flatnonzero(A[i]) for i in range(n)]
    for s in range(n):
        D[s, s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = D[s, u] + 1
            for v in adj[u]:
                vi = int(v)
                if D[s, vi] == -1:
                    D[s, vi] = du
                    q.append(vi)
    return D


def stationary_pi(A):
    P = A.astype(float) / A.sum(axis=1, keepdims=True)
    evals, evecs = np.linalg.eig(P.T)
    idx = int(np.argmin(np.abs(evals - 1.0)))
    pi = np.abs(evecs[:, idx].real)
    return pi / np.sum(pi)


def find_equalized_weights(C):
    n = C.shape[0]
    Cf = C.astype(float)
    try:
        z = np.linalg.solve(Cf, np.ones(n))
        if np.all(z > 1e-12):
            x = z / np.sum(z)
            a = 1.0 / np.sum(z)
            if np.max(np.abs(Cf @ x - a)) < 1e-10:
                return x, float(a), True
    except np.linalg.LinAlgError:
        pass
    c = np.zeros(n + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-Cf, np.ones((n, 1))])
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0])
    bounds = [(1e-6, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if res.success:
        x = res.x[:n]
        x = x / np.sum(x)
        rs = Cf @ x
        return x, float(np.min(rs)), (np.max(rs) - np.min(rs)) < 1e-9
    x = np.ones(n) / n
    rs = Cf @ x
    return x, float(np.min(rs)), (np.max(rs) - np.min(rs)) < 1e-9


# =============================================================================
# 2. Track A Verification Sections (A1 - A4)
# =============================================================================

def analyze_kernel_trackA(name, C, x, is_eq):
    n = C.shape[0]
    Cf = C.astype(float)
    X_half = np.diag(np.sqrt(x))
    Mt = X_half @ Cf @ X_half
    v = np.sqrt(x)
    P = np.eye(n) - np.outer(v, v)
    row_sums = Cf @ x
    a_bar = float(x @ row_sums)
    W = Cf + Cf.T
    G = np.ones((n, n)) - W
    U = Cf - Cf.T
    Gt = X_half @ G @ X_half
    Ut = X_half @ U @ X_half
    g = 1.0 - 2.0 * a_bar
    delta = G @ x - g
    sigma2 = float(np.sum(x * delta * delta))

    Q_full, _ = np.linalg.qr(np.column_stack([v, np.eye(n)]))
    if abs(abs(float(Q_full[:, 0] @ v)) - 1.0) > 1e-10:
        U_svd, _, _ = np.linalg.svd(P)
        Q_perp = U_svd[:, :n - 1]
    else:
        Q_perp = Q_full[:, 1:]
    B_sub = Q_perp.T @ Mt @ Q_perp
    GP_sub = Q_perp.T @ Gt @ Q_perp
    KP_sub = 0.5 * Q_perp.T @ Ut @ Q_perp

    T_schur, _ = schur(B_sub, output="complex")
    eigs_sub = np.diag(T_schur)
    N_strict = np.triu(T_schur, k=1)
    N_frob2 = float(np.sum(np.abs(N_strict) ** 2))
    xs = eigs_sub.real
    ys = eigs_sub.imag
    sum_x2 = float(np.sum(xs ** 2))
    sum_y2 = float(np.sum(ys ** 2))
    nonreal_mask = np.abs(ys) > 1e-11
    tau_all = float(max(0.0, np.max(xs))) if len(xs) > 0 else 0.0
    tau_im = float(max(0.0, np.max(xs[nonreal_mask]))) if np.any(nonreal_mask) else 0.0

    B_frob2 = float(np.sum(B_sub ** 2))
    F_bin = float(np.sum(np.outer(x, x) * Cf * (1.0 - Cf)))
    comm_BB = B_sub @ B_sub.T - B_sub.T @ B_sub
    comm_GK = GP_sub @ KP_sub - KP_sub @ GP_sub
    comm_err = float(np.linalg.norm(comm_BB - comm_GK, "fro"))
    comm_frob = float(np.linalg.norm(comm_GK, "fro"))
    comm_frob2 = comm_frob * comm_frob

    # Perron-sharpened Eberlein bound: ||N||_F >= sqrt(2 a^2 + ||[G_P, K_P]||_F / sqrt(2)) - sqrt(2) a
    perron_N_lb = max(0.0, math.sqrt(2.0 * a_bar * a_bar + comm_frob / math.sqrt(2.0)) - math.sqrt(2.0) * a_bar)
    kdw_gap = 4.0 * B_frob2 * N_frob2 - 2.0 * (N_frob2 ** 2) - comm_frob2

    q_win = None
    if is_eq:
        if 1.0 / 3.0 - 1e-10 <= a_bar < 0.5:
            q_win = 3
        elif 1.0 / 4.0 - 1e-10 <= a_bar < 1.0 / 3.0:
            q_win = 4
    Delta_SN = sigma2 + N_frob2
    tau_old = c0_q_float(q_win, a_bar) / (5.0 * a_bar) if q_win in (3, 4) else 0.0
    tau_new = (c0_q_float(q_win, a_bar) + a_bar * Delta_SN) / (3.0 * (a_bar - Delta_SN)) if (q_win in (3, 4) and a_bar > Delta_SN) else 0.0

    min_l09 = None
    if q_win in (3, 4):
        u_cap = 0.60 if q_win == 3 else 0.67
        I_n = np.eye(n)
        vals = []
        for R in np.linspace(0.0, u_cap / a_bar, 35):
            MR = Mt @ np.linalg.inv(I_n - R * Mt)
            vals.append(2.0 * float(np.trace(MR @ MR @ MR)) - eval_B_q_3rd(q_win, R, a_bar))
        min_l09 = min(vals)

    return {
        "name": name, "n": n, "a": a_bar, "is_eq": is_eq, "q_win": q_win,
        "sigma2": sigma2, "F_bin": F_bin, "sum_x2": sum_x2, "sum_y2": sum_y2,
        "N_frob2": N_frob2, "Delta_SN": Delta_SN, "comm_err": comm_err,
        "comm_frob2": comm_frob2, "perron_N_lb": perron_N_lb, "kdw_gap": kdw_gap,
        "tau_all": tau_all, "tau_im": tau_im, "tau_old": tau_old, "tau_new": tau_new,
        "min_l09": min_l09,
    }


def verify_trackA_section1_and_2():
    print("=" * 96)
    print("TRACK A1-A2: ZERO-LINEAR-TERM RHP MOBIUS LEMMA & EXACT BERNSTEIN SCHUR+RHP CLOSURE (q=3,4)")
    print("=" * 96)

    # 1. Exact 1-line polynomial identity: 3 - 18*r + 96*r^3 == 3*(1 - 4*r)^2*(1 + 2*r)
    lhs_id = [Fraction(3), Fraction(-18), Fraction(0), Fraction(96)]
    rhs_id = poly_scale(Fraction(3), poly_mul(poly_pow([Fraction(1), Fraction(-4)], 2), [Fraction(1), Fraction(2)]))
    assert lhs_id == rhs_id
    print("  [PASS] Exact 1-line factorization: 3 - 18r + 96r^3 = 3(1 - 4r)^2(1 + 2r) >= 0.")

    # 2. Verify Constant-3 RHP Zone (s = R*x <= 1/36) and Global Zero-Linear-Term Bound (C=24, p=5)
    min_const3 = 1e9
    min_glob24 = 1e9
    for s in np.linspace(0.0, 1.0 / 36.0, 80):
        ws = np.linspace(1e-7, max(1e-6, 0.999 - s * s), 200)
        pv = s * (1.0 - s) - ws
        D = (1.0 - s) ** 2 + ws
        re_val = pv * (pv * pv - 3.0 * ws) / (D ** 3)
        min_const3 = min(min_const3, float(np.min(re_val + 3.0 * s * ws)))
    for s in np.linspace(0.0, 0.95, 150):
        ws = np.linspace(1e-7, max(1e-6, 0.999 - s * s), 200)
        pv = s * (1.0 - s) - ws
        D = (1.0 - s) ** 2 + ws
        re_val = pv * (pv * pv - 3.0 * ws) / (D ** 3)
        bound = -3.0 * s * ws * (1.0 + 24.0 * s * s / ((1.0 - s) ** 5))
        min_glob24 = min(min_glob24, float(np.min(re_val - bound)))
    assert min_const3 >= -1e-14 and min_glob24 >= -1e-14
    print(f"  [PASS] Lemma A2a (Constant-3 Zone, Rx <= 1/36): min slack = {min_const3:+.2e}")
    print(f"  [PASS] Lemma A2b (Global Zero-Linear-Term RHP Bound, C=24, p=5): min slack = {min_glob24:+.2e}")

    # 3. Exact Fraction Bernstein certificates for full all-Delta Schur+RHP closure (q=3 and q=4)
    # 3a. Universal cubic cap: 6*u^3 + 2*u^2 + 3*u > 1 at u_tau = 13/50 => tau_im < (13/50)*a
    u_tau = Fraction(13, 50)
    cubic_val = 6 * u_tau ** 3 + 2 * u_tau ** 2 + 3 * u_tau
    assert cubic_val == Fraction(63791, 62500) > 1
    # 3b. Upper bound c0^[3](a) + a^2(1-2a) <= 2a^3 on [1/3, 1/2] (exact identity == 2a^3 at q=4!)
    c0_3 = c_poly_exact(3, 0)
    P_ub3 = poly_add([Fraction(0), Fraction(0), Fraction(-1), Fraction(4)], poly_scale(Fraction(-1), c0_3))
    B_ub3 = bernstein_on_interval(P_ub3, Fraction(1, 3), Fraction(1, 2))
    assert B_ub3 == [Fraction(0), Fraction(0), Fraction(1, 4)]
    c0_4 = c_poly_exact(4, 0)
    assert poly_add(c0_4, [Fraction(0), Fraction(0), Fraction(1), Fraction(-2)]) == [Fraction(0), Fraction(0), Fraction(0), Fraction(2)]
    print(f"  [PASS] Universal cubic cap: 6(13/50)^3 + 2(13/50)^2 + 3(13/50) = {cubic_val} > 1 => tau_im < (13/50)a.")
    print(f"  [PASS] Exact identity c0^[4](a)+a^2(1-2a) == 2a^3; q=3 excess Bernstein = {[str(x) for x in B_ub3]} >= 0.")

    # 3c. Linearized log-concave two-endpoint Bernstein certificates for q=3 and q=4
    K_num = Fraction(24) * (2 * u_tau ** 2 - 4 * u_tau ** 4)
    u_min = Fraction(1, 36) / u_tau  # = 25/234
    assert u_min == Fraction(25, 234)
    for q, lo, hi, u_cap in [(3, Fraction(1, 3), Fraction(1, 2), Fraction(3, 5)),
                             (4, Fraction(1, 4), Fraction(1, 3), Fraction(2, 3))]:
        c2 = c_poly_exact(q, 2)
        c3 = c_poly_exact(q, 3)
        c4 = c_poly_exact(q, 4)
        fac1 = Fraction(35, 36) ** 5
        fac2 = (1 - u_cap * u_tau) ** 5
        A1 = poly_add(poly_mul([Fraction(0), Fraction(0), Fraction(1)], c2),
                      poly_add(poly_scale(u_min, poly_mul([Fraction(0), Fraction(1)], c3)),
                               poly_scale(u_min ** 2, c4)))
        P1 = poly_add(poly_scale(fac1, A1), [Fraction(0)] * 7 + [-K_num])
        A2 = poly_add(poly_mul([Fraction(0), Fraction(0), Fraction(1)], c2),
                      poly_add(poly_scale(u_cap, poly_mul([Fraction(0), Fraction(1)], c3)),
                               poly_scale(u_cap * u_min, c4)))
        P2 = poly_add(poly_scale(fac2, A2), [Fraction(0)] * 7 + [-K_num])
        B1 = bernstein_on_interval(P1, lo, hi)
        B2 = bernstein_on_interval(P2, lo, hi)
        assert min(B1) > 0 and min(B2) > 0
        print(f"  [PASS] Thm A3 (q={q}, ALL Delta_SN in [0, a(1-2a)]): "
              f"min B(R_min)={float(min(B1)):+.4e} > 0, min B(R_max)={float(min(B2)):+.4e} > 0.")

    # 3d. Spectrum-only normal obstruction witness (exact 4x4 spectrum obeying (4.1a)-(4.1b) with 2*T3 = -1/32 < 0!)
    # lam_1 = 3/8, lam_2 = -1/8, lam_{3,4} = 1/8 +/- i*sqrt(6)/8
    a_ob = Fraction(3, 8)
    x2_sum = Fraction(-1, 8) ** 2 + 2 * Fraction(1, 8) ** 2
    y2_sum = 2 * Fraction(6, 64)
    assert x2_sum == a_ob * (1 - 2 * a_ob) / 2 and y2_sum == a_ob / 2
    two_T3 = 2 * (a_ob ** 3 + Fraction(-1, 8) ** 3 + 2 * (Fraction(1, 8) ** 3 - 3 * Fraction(1, 8) * Fraction(6, 64)))
    assert two_T3 == Fraction(-1, 32) < 0 < (3 * a_ob - 1) ** 2
    print(f"  [PASS] Exact 4x4 spectrum-only barrier at a=3/8, tau_im=1/8: "
          f"sum x^2={x2_sum}, sum y^2={y2_sum}, 2T_3={two_T3} < 0 < (3a-1)^2={(3*a_ob-1)**2}.")


def verify_trackA_section3_and_4():
    print("\n" + "=" * 96)
    print("TRACK A3-A4: BINARY RHP CENSUS, SCHUR IDENTITIES, FOUR-SECTOR (4.3) & ORIENTATION SIGNAL")
    print("=" * 96)

    PRIME_ROWS = {
        "prime_0": ("000000110010", "001100001001", "100000001010", "001011001001",
                    "100001010010", "101000010010", "010100000100", "010000100100",
                    "100010000010", "010100000001", "000000110100", "101011001000"),
        "prime_1": ("000000110", "001110000", "100000001", "001011001", "100001000",
                    "101000010", "010100000", "010000100", "100010010"),
        "prime_2": ("0010100011", "0011000100", "0001110000", "0000010100", "0001011001",
                    "0000001100", "0100000100", "1000000000", "0111011000", "0101011010"),
        "prime_4": ("01101000", "00110000", "00011100", "00000101",
                    "00010110", "00000011", "01000001", "10000000"),
        "S1_top0_n11": ("01110000000", "00111100000", "00011010000", "00001111000",
                        "00000111100", "00000011101", "00000001110", "00000000111",
                        "10000000011", "11000000000", "10100000010"),
    }
    C3, C4, C5, C7, C8, C10 = (
        circulant(3, [1]), circulant(4, [1]), circulant(5, [1]),
        circulant(7, [1, 2]), circulant(8, [1, 3]), circulant(10, [1, 2, 3]),
    )
    K1 = np.zeros((1, 1), dtype=np.int8)

    graphs = [
        ("C4^1", C4), ("C7^{1,2}", C7), ("C10^{1,2,3}", C10), ("C13^{1..4}", circulant(13, [1, 2, 3, 4])),
        ("C11^{1,2,4}", circulant(11, [1, 2, 4])), ("C15^{1,2,4,8}", circulant(15, [1, 2, 4, 8])),
        ("C19^{3,4,5,6,18}", circulant(19, [3, 4, 5, 6, 18])),
        ("C5^1(QF4)", C5), ("C9^{1,2}(QF4)", circulant(9, [1, 2])), ("C13^{1,2,3}(QF4)", circulant(13, [1, 2, 3])),
        ("D21(1,4)_12v", build_d21(1, 4)), ("D21(2,7)_21v", build_d21(2, 7)),
        ("D21_60v", build_d21_60v()), ("D30_144v", build_144v_prime_nodom()),
        ("C7_sep3_15v(D27)", cd_twist(7, [(0, 1, 3), (3, 4, 3)])),
        ("C7_r4_13v(D27)", cd_twist(7, [(2, 3, 4)])),
        ("C10_5pair_28v(D27)", cd_twist(10, [(2 * i, 2 * i + 1, r) for i, r in enumerate([2, 4, 4, 2, 2])])),
        ("SAT14", lex_sub(C4, [K1, C4, K1, C8])),
        ("BLK_SAT24", lex_sub(C4, [C4, C8, C8, C4])),
        ("C4[C4]_16v", lex_sub(C4, [C4] * 4)), ("C7[C4]_28v", lex_sub(C7, [C4] * 7)),
        ("C4[C3]_12v", lex_sub(C4, [C3] * 4)), ("C4[C3,I2,C3,K1]_9v", lex_sub(C4, [C3, np.zeros((2, 2), dtype=np.int8), C3, K1])),
        ("C5[C3]_15v", lex_sub(C5, [C3] * 5)), ("P7_0d", paley(7)),
    ]
    for pname, rows in PRIME_ROWS.items():
        graphs.append((pname, from_bitrows(rows)))
    P7f = paley(7).copy(); P7f[0, 1] = 0; P7f[1, 0] = 1
    graphs.append(("P7_flip1", P7f))
    P11f = paley(11).copy(); P11f[0, 1] = 0; P11f[1, 0] = 1
    graphs.append(("P11_flip1", P11f))

    kernels = []
    for name, A in graphs:
        x, _, eq = find_equalized_weights(A)
        kernels.append((name + "[0d]", A.astype(float), x, eq))
        if A.shape[0] <= 24 and is_qfree(A, 3):
            Chd = A.astype(float) + 0.5 * np.eye(A.shape[0])
            xh, _, eqh = find_equalized_weights(Chd)
            kernels.append((name + "[hd]", Chd, xh, eqh))
    for kb in (4, 8):
        T3I = lex_sub(C3, [np.zeros((kb, kb), dtype=np.int8)] * 3).astype(float) + 0.5 * np.eye(3 * kb)
        x, _, eq = find_equalized_weights(T3I)
        kernels.append((f"T3[I_{kb}][hd]", T3I, x, eq))

    max_schur_err = 0.0
    max_comm_err = 0.0
    min_kdw = 1e9
    min_perron_gap = 1e9
    newly_closed = []
    boosts = []

    print(f"  {'Kernel':<22} {'q':>1} {'a':>6} {'sig2':>7} {'||N||2':>7} {'tau_im':>7} {'old_thr':>7} {'NEW_thr':>7} {'gain':>5} {'minL09':>9}")
    print("  " + "-" * 92)
    for name, C, x, is_eq in kernels:
        r = analyze_kernel_trackA(name, C, x, is_eq)
        max_comm_err = max(max_comm_err, r["comm_err"])
        min_kdw = min(min_kdw, r["kdw_gap"])
        min_perron_gap = min(min_perron_gap, math.sqrt(max(0.0, r["N_frob2"])) - r["perron_N_lb"])
        if is_eq and r["F_bin"] < 1e-12:
            a, s2 = r["a"], r["sigma2"]
            err_a = abs((r["sum_x2"] + 0.5 * r["N_frob2"]) - (a * (1.0 - 2.0 * a) - s2) / 2.0)
            err_b = abs((r["sum_y2"] + 0.5 * r["N_frob2"]) - (a - s2) / 2.0)
            max_schur_err = max(max_schur_err, err_a, err_b)
        if r["q_win"] in (3, 4):
            assert r["min_l09"] >= -1e-12, f"L09 fail on {name}: {r['min_l09']}"
            gain = (r["tau_new"] / r["tau_old"]) if r["tau_old"] > 1e-12 else 0.0
            if gain > 0:
                boosts.append((gain, name))
            was_open = r["tau_all"] > r["tau_old"] + 1e-12
            now_closed = r["tau_im"] <= r["tau_new"] + 1e-12
            if was_open and now_closed:
                newly_closed.append(name)
            if name in ("C4^1[hd]", "C7^{1,2}[0d]", "C7^{1,2}[hd]", "C13^{1..4}[hd]",
                        "C15^{1,2,4,8}[0d]", "C19^{3,4,5,6,18}[0d]", "C5^1(QF4)[hd]",
                        "D21(1,4)_12v[0d]", "D21(2,7)_21v[0d]", "D21_60v[0d]", "D30_144v[0d]",
                        "C7_sep3_15v(D27)[0d]", "C7_r4_13v(D27)[hd]", "C10_5pair_28v(D27)[0d]",
                        "prime_1[0d]", "prime_2[0d]", "prime_2[hd]", "prime_4[0d]",
                        "C4[C4]_16v[hd]", "T3[I_4][hd]", "P7_flip1[0d]"):
                print(f"  {name:<22} {r['q_win']:>1} {r['a']:>6.4f} {r['sigma2']:>7.5f} {r['N_frob2']:>7.5f} "
                      f"{r['tau_im']:>7.5f} {r['tau_old']:>7.5f} {r['tau_new']:>7.5f} {gain:>4.2f}x {r['min_l09']:>+9.2e}")
        elif name in ("D21(1,4)_12v[0d]", "D21(2,7)_21v[0d]", "D21_60v[0d]", "D30_144v[0d]", "SAT14[hd]", "BLK_SAT24[hd]"):
            print(f"  {name:<22} - {r['a']:>6.4f} {r['sigma2']:>7.5f} {r['N_frob2']:>7.5f} "
                  f"{r['tau_im']:>7.5f}  (is_eq={r['is_eq']}, outside q=3,4 eq window)")

    assert max_schur_err < 1e-13 and max_comm_err < 1e-13
    assert min_kdw >= -1e-13 and min_perron_gap >= -1e-12
    boosts.sort(reverse=True)
    print(f"  [PASS] Split Schur (4.1a)-(4.1b) max err = {max_schur_err:.2e}; [B,B*]=[GP,KP] max err = {max_comm_err:.2e}.")
    print(f"  [PASS] Perron commutator LB min slack = {min_perron_gap:+.2e}; KDW min gap = {min_kdw:+.2e}.")
    print(f"  [PASS] Newly closed by Thm A3: {newly_closed}; top threshold gain = {boosts[0][0]:.2f}x ({boosts[0][1]}).")

    # 4. Four-Sector Binary Separation R4e (4.3) & All-R Orientation Signal R4f
    # Binary-only test: on A_supp = {(i,j): C_ij > 0, i != j}, binary zero-diag QFree(3) obeys:
    #   sA := 2 sum_{(i,j) in A} (MR^2)_{ji} (MR)_{ij} >= 2 tr(A_bin_tilde MR^2), and sI, sAT, sG >= 0.
    bin_pass = 0
    for lbl, A in [("C7^{1,2}", C7), ("C10^{1,2,3}", C10), ("C15^{1,2,4,8}", circulant(15, [1, 2, 4, 8])),
                   ("D21(1,4)", build_d21(1, 4)), ("C7_sep3", cd_twist(7, [(0, 1, 3), (3, 4, 3)])),
                   ("prime_2", from_bitrows(PRIME_ROWS["prime_2"]))]:
        x, _, _ = find_equalized_weights(A)
        n = A.shape[0]
        Xh = np.diag(np.sqrt(x))
        Mt = Xh @ A.astype(float) @ Xh
        a = float(x @ A @ x)
        R = 0.3 / a
        I_n = np.eye(n)
        MR = Mt @ np.linalg.inv(I_n - R * Mt)
        MR2 = MR @ MR
        A_mask = A.astype(float)
        sA = 2.0 * float(np.sum(MR2.T * MR * A_mask))
        sI = 2.0 * float(np.sum(MR2.T * MR * I_n))
        sAT = 2.0 * float(np.sum(MR2.T * MR * A_mask.T))
        sG = 2.0 * float(np.sum(MR2.T * MR * (1.0 - I_n - A_mask - A_mask.T)))
        lb_A = 2.0 * float(np.trace(Mt @ MR2))
        lb_AG = lb_A + 2.0 * R * float(np.trace((Mt @ Mt) @ MR2))
        assert sA >= lb_A - 1e-13 and sA + sG >= lb_AG - 1e-13
        assert sI >= -1e-14 and sAT >= -1e-14 and sG >= -1e-14
        assert abs((sI + sA + sAT + sG) - 2.0 * float(np.trace(MR2 @ MR))) < 1e-13
        # Verify universal all-R orientation identity R4f: MR - MR^T == (I - R Mt)^{-1} (Mt - Mt^T) (I - R Mt^T)^{-1}
        inv_L = np.linalg.inv(I_n - R * Mt)
        ori_err = float(np.linalg.norm((MR - MR.T) - inv_L @ (Mt - Mt.T) @ inv_L.T, "fro"))
        assert ori_err < 1e-12
        # Check projected B_R resolvent Schur imaginary floor on v^perp (exact equality + op-norm lower bound)
        v_vec = np.sqrt(x)
        Qf, _ = np.linalg.qr(np.column_stack([v_vec, np.eye(n)]))
        Qp = Qf[:, 1:]
        B_sub = Qp.T @ Mt @ Qp
        I_sub = np.eye(n - 1)
        B_R = B_sub @ np.linalg.inv(I_sub - R * B_sub)
        T_R, _ = schur(B_R, output="complex")
        imag2_R = float(np.sum(np.diag(T_R).imag ** 2))
        NR_frob2 = float(np.sum(np.abs(np.triu(T_R, k=1)) ** 2))
        skew_R_frob2 = 0.25 * float(np.linalg.norm(B_R - B_R.T, "fro") ** 2)
        assert abs((imag2_R + 0.5 * NR_frob2) - skew_R_frob2) < 1e-12
        op_B = float(np.linalg.norm(I_sub - R * B_sub, 2))
        skew_0_frob2 = 0.25 * float(np.linalg.norm(B_sub - B_sub.T, "fro") ** 2)
        assert skew_R_frob2 >= skew_0_frob2 / (op_B ** 4) - 1e-12
        bin_pass += 1

    # Strict separation on fractional/half-diag/Pauli controls:
    # (i) 0.9 C7^{1,2} at R=0.05 fails sA >= 2 tr(A_bin_tilde MR^2) because (K_R)_{ij} ~ 0.9 < 1!
    x7 = np.ones(7) / 7.0
    Xh7 = np.diag(np.sqrt(x7))
    Mt_09 = Xh7 @ (0.9 * C7.astype(float)) @ Xh7
    Ab_7 = Xh7 @ C7.astype(float) @ Xh7
    MR_09 = Mt_09 @ np.linalg.inv(np.eye(7) - 0.05 * Mt_09)
    MR2_09 = MR_09 @ MR_09
    gap_09 = 2.0 * float(np.sum(MR2_09.T * MR_09 * C7.astype(float))) - 2.0 * float(np.trace(Ab_7 @ MR2_09))
    assert gap_09 < -1e-4

    # (ii) C4^hd fails zero-diag sA >= 2 tr(M MR^2) because half-diag mass lies on I
    x4 = np.ones(4) / 4.0
    C4_hd = C4.astype(float) + 0.5 * np.eye(4)
    Mt_c4h = 0.25 * C4_hd
    MR_c4h = Mt_c4h @ np.linalg.inv(np.eye(4) - (0.3 / 0.375) * Mt_c4h)
    MR2_c4h = MR_c4h @ MR_c4h
    gap_c4h = 2.0 * float(np.sum(MR2_c4h.T * MR_c4h * C4.astype(float))) - 2.0 * float(np.trace(Mt_c4h @ MR2_c4h))
    assert gap_c4h < -0.01

    # (iii) K4 x K3 Pauli (24x24): exact 0.5 tr(M^3) = -5/1152 < 0 and 48 strictly negative entries in M_R!
    M1 = np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=float)
    M2 = np.array([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]], dtype=float)
    M3 = np.array([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], dtype=float)
    A1 = (math.sqrt(3.0) / 2.0) * (M1 - M2)
    A2 = 0.5 * (M1 + M2 - 2.0 * M3)
    B3 = np.array([[0, 1, -1], [-1, 0, 1], [1, -1, 0]], dtype=float)
    G_rook = np.zeros((12, 12))
    for i in range(12):
        r1, c1 = divmod(i, 3)
        for j in range(12):
            r2, c2 = divmod(j, 3)
            if (r1 == r2) != (c1 == c2):
                G_rook[i, j] = 1.0
    S_rook = 0.5 * (np.ones((12, 12)) - G_rook)
    sx = np.array([[0, 1], [1, 0]], dtype=float)
    sz = np.array([[1, 0], [0, -1]], dtype=float)
    C_pauli = np.kron(S_rook, np.eye(2)) + np.kron(0.5 * np.kron(A1, B3), sx) + np.kron(0.5 * np.kron(A2, B3), sz)
    M_pauli = C_pauli / 12.0
    tr3_pauli = 0.5 * float(np.trace(M_pauli @ M_pauli @ M_pauli))
    assert abs(tr3_pauli - (-5.0 / 1152.0)) < 1e-14
    MR_pauli = M_pauli @ np.linalg.inv(np.eye(24) - (0.3 / (7.0 / 24.0)) * M_pauli)
    neg_pauli = int(np.sum(MR_pauli < -1e-12))
    assert neg_pauli == 48
    print(f"  [PASS] Four-sector R4e & all-R orientation R4f passed on {bin_pass}/{bin_pass} binary QFree(3) digraphs.")
    print(f"  [PASS] Strict separation: 0.9*C7 gap={gap_09:+.5f}, C4^hd gap={gap_c4h:+.5f}, K4xK3 Pauli 0.5tr(M^3)=-5/1152 & {neg_pauli} neg entries in M_R.")

    # 5. Deterministic SA search for RHP-maximizing binary QFree(3) kernels (n=11, 3-out-regular start from slack C_11^{1,2,3})
    rng = np.random.default_rng(20260408)
    A_sa = circulant(11, [1, 2, 3]).copy()
    best_tau = 0.0
    sa_accepts = 0
    for _ in range(250):
        u = int(rng.integers(0, 11))
        outs = np.flatnonzero(A_sa[u])
        v_old = int(outs[rng.integers(0, len(outs))])
        cands = [w for w in range(11) if w != u and A_sa[u, w] == 0 and A_sa[w, u] == 0]
        if not cands:
            continue
        v_new = int(cands[rng.integers(0, len(cands))])
        A_try = A_sa.copy()
        A_try[u, v_old] = 0
        A_try[u, v_new] = 1
        if not is_qfree(A_try, 3):
            continue
        x_try, a_try, eq_try = find_equalized_weights(A_try)
        if not eq_try:
            continue
        r_try = analyze_kernel_trackA("sa", A_try.astype(float), x_try, True)
        if r_try["tau_im"] >= best_tau - 0.015:
            A_sa = A_try
            sa_accepts += 1
            if r_try["tau_im"] > best_tau:
                best_tau = r_try["tau_im"]
        if r_try["q_win"] in (3, 4):
            assert r_try["min_l09"] >= -1e-12
    assert sa_accepts > 0
    print(f"  [PASS] Deterministic Track A SA (n=11 binary QFree(3)): {sa_accepts} accepted moves, max tau_im={best_tau:.5f}, 0 L09 violations.")


# =============================================================================
# 3. Track B: Fast Damped-Newton Sinkhorn & Verification Sections (B1 - B3)
# =============================================================================

def sinkhorn_newton(D, beta, x=None, tol=1e-13, max_iter=80):
    """Damped-Newton solver for Sinkhorn scaling S_ij = exp(u_i + v_j - beta D_ij), S1 = S^T 1 = x."""
    n = D.shape[0]
    xv = np.ones(n, dtype=float) if x is None else np.asarray(x, dtype=float)
    log_x = np.log(xv)
    if beta == 0.0:
        tot = float(np.sum(xv))
        S = np.outer(xv, xv) / tot
        u = log_x - 0.5 * math.log(tot)
        return S, np.exp(u), np.ones(n), u, u.copy()
    M = -beta * D.astype(float)
    u = 0.5 * log_x
    v = 0.5 * log_x
    for _ in range(5):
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
        r_sum = S.sum(axis=1)
        c_sum = S.sum(axis=0)
        grad_u = r_sum - xv
        grad_v = c_sum - xv
        if max(float(np.max(np.abs(grad_u))), float(np.max(np.abs(grad_v)))) < tol:
            break
        H = np.zeros((2 * n, 2 * n), dtype=float)
        H[:n, :n] = np.diag(r_sum)
        H[n:, n:] = np.diag(c_sum)
        H[:n, n:] = S
        H[n:, :n] = S.T
        H[n, n] += float(xv[0])
        rhs = -np.concatenate([grad_u, grad_v])
        try:
            step = np.linalg.solve(H, rhs)
        except np.linalg.LinAlgError:
            H += 1e-10 * np.eye(2 * n)
            step = np.linalg.solve(H, rhs)
        du, dv = step[:n], step[n:]
        f0 = dual_obj(u, v)
        slope = float(np.dot(grad_u, du) + np.dot(grad_v, dv))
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


def osborne_balance(A, x=None, tol=1e-13, max_iter=5000):
    n = A.shape[0]
    if x is None:
        W = A.astype(float)
    else:
        sx = np.sqrt(x)
        W = sx[:, None] * A.astype(float) * sx[None, :]
    theta = np.zeros(n)
    for _ in range(max_iter):
        num = W.T @ np.exp(theta)
        den = W @ np.exp(-theta)
        theta_new = 0.5 * np.log(num / den)
        theta_new -= np.mean(theta_new)
        if np.max(np.abs(theta_new - theta)) < tol:
            theta = theta_new
            break
        theta = theta_new
    r = np.exp(theta)
    W_bal = (r[:, None] * W) / r[None, :]
    return r, W_bal


def B_qd_and_rate(q, d, beta):
    ms = np.arange(1, q + 1, dtype=float)
    exps = np.exp(-ms * beta)
    Z = 1.0 + d * float(np.sum(exps))
    return math.log(Z), (d * float(np.sum(ms * exps))) / Z


def verify_trackB_section1_foundations():
    print("\n" + "=" * 96)
    print("TRACK B1: SINKHORN-SCHRODINGER (M.1)-(M.4) & WEIGHTED H(x) THERMODYNAMIC FOUNDATIONS")
    print("=" * 96)

    PRIME0 = from_bitrows((
        "000000110010", "001100001001", "100000001010", "001011001001",
        "100001010010", "101000010010", "010100000100", "010000100100",
        "100010000010", "010100000001", "000000110100", "101011001000",
    ))
    cases = [
        ("C7^{1,2} (q=3, reg)", circulant(7, [1, 2]), 3),
        ("D21(1,4) (q=3, irreg)", build_d21(1, 4), 3),
        ("prime_0 (q=3, irreg)", PRIME0, 3),
        ("C9^{1,2} (q=4, reg)", circulant(9, [1, 2]), 4),
    ]
    for name, A, q in cases:
        n = A.shape[0]
        D = shortest_path_matrix(A)
        off = ~np.eye(n, dtype=bool)
        assert int(np.min((D + D.T)[off])) >= q + 1
        beta0 = 1.0
        S, p, r, _, _ = sinkhorn_newton(D, beta0)
        assert np.max(np.abs(S.sum(axis=1) - 1.0)) < 1e-12
        assert np.max(np.abs(S.sum(axis=0) - 1.0)) < 1e-12
        # Check (M.1) factorization & (M.2) girth repulsion
        S_rec = np.outer(p, p) * (r[:, None] / r[None, :]) * np.exp(-beta0 * D)
        assert np.max(np.abs(S - S_rec)) < 1e-12
        diag_prod = np.outer(np.diag(S), np.diag(S))
        assert float(np.max((S * S.T / diag_prod)[off])) <= math.exp(-(q + 1) * beta0) + 1e-12
        # Check Osborne limit (unweighted & pi-weighted)
        _, _, r_hi, _, _ = sinkhorn_newton(D, 14.0)
        r_osb, A_bal = osborne_balance(A)
        osb_err = float(np.max(np.abs(r_hi - r_osb)))
        assert osb_err < 1e-5
        # Check (M.3) exact n log n conservation
        val_u, _ = quad(lambda b: float(np.sum(sinkhorn_newton(D, b, tol=1e-12)[0] * D)),
                        0.0, 22.0, epsabs=1e-8, epsrel=1e-8, limit=80)
        val_u += float(np.sum(A_bal)) * math.exp(-22.0)
        err_u = abs(val_u - n * math.log(n))
        assert err_u < 1e-7
        # Check weighted (M.3) with x = pi: exact H(pi) conservation!
        pi = stationary_pi(A)
        H_pi = -float(np.sum(pi * np.log(pi)))
        r_osb_pi, W_bal_pi = osborne_balance(A, x=pi)
        val_w, _ = quad(lambda b: float(np.sum(sinkhorn_newton(D, b, x=pi, tol=1e-12)[0] * D)),
                        0.0, 22.0, epsabs=1e-8, epsrel=1e-8, limit=80)
        val_w += float(np.sum(W_bal_pi)) * math.exp(-22.0)
        err_w = abs(val_w - H_pi)
        assert err_w < 1e-7
        # Check (M.4) exact primal-dual KL remainder with Q_u^{(0)} = (1-u)(I - uP)^{-1}
        P_rw = A.astype(float) / A.sum(axis=1, keepdims=True)
        u_par = math.exp(-beta0)
        Q0 = (1.0 - u_par) * np.linalg.inv(np.eye(n) - u_par * P_rw)
        Sw, _, _, _, _ = sinkhorn_newton(D, beta0, x=pi)
        phi_w = -float(np.sum(pi * np.log(np.diag(Sw) / pi)))
        H_Q0 = -np.sum(np.where(Q0 > 0, Q0 * np.log(np.maximum(Q0, 1e-300)), 0.0), axis=1)
        primal_val = float(np.sum(pi * (H_Q0 - beta0 * np.sum(Q0 * D, axis=1))))
        kl_rem = float(np.sum(np.where(Q0 > 0, (pi[:, None] * Q0) * np.log(np.maximum(pi[:, None] * Q0, 1e-300) / Sw), 0.0)))
        assert abs((phi_w - primal_val) - kl_rem) < 1e-12 and kl_rem >= -1e-14
        # Also check unweighted (M.4)
        lhs_m4 = -float(np.sum(pi * np.log(np.diag(S))))
        assert lhs_m4 >= primal_val - 1e-12
        print(f"  [PASS] {name:<22}: osb_err={osb_err:.2e}, (M.3)unw_err={err_u:.2e}, (M.3)wtd_err={err_w:.2e}, exact KL_rem={kl_rem:+.5f}")

    # Verify exact Eulerian O(u^2) expansion: Phi_Sink(D; beta) = d_avg*u + (|N2|/n - (1/(2n)) sum d_i^2)*u^2 + O(u^3)
    A_eul = blowup_unweighted(build_d21(2, 7), [1, 2, 1] * 7)
    n_e = A_eul.shape[0]
    D_e = shortest_path_matrix(A_eul)
    degs = A_eul.sum(axis=1).astype(float)
    d_avg = float(np.mean(degs))
    c2_pred = float(np.sum(D_e == 2)) / n_e - 0.5 * float(np.mean(degs ** 2))
    beta_t = 13.0
    u_t = math.exp(-beta_t)
    S_t, _, _, _, _ = sinkhorn_newton(D_e, beta_t, tol=1e-15)
    phi_t = -float(np.mean(np.log(np.diag(S_t))))
    c2_emp = (phi_t - d_avg * u_t) / (u_t ** 2)
    assert abs(c2_emp - c2_pred) < 1e-3
    print(f"  [PASS] Exact Eulerian O(u^2) law on Eul D21(2,7): pred={c2_pred:+.5f} vs emp(b=13)={c2_emp:+.5f}.")

    # Verify exact non-Eulerian d-out-regular pi-weighted O(u^2) SNC law:
    # Phi_Sink(D, pi; beta) - B_{q,d}(beta) = (E_pi[|N2+|] - d) u^2 + O(u^3)
    A_ne = build_clone_non_eulerian(7, [1, 2])
    D_ne = shortest_path_matrix(A_ne)
    pi_ne = stationary_pi(A_ne)
    r_osb_ne, W_ne = osborne_balance(A_ne, x=pi_ne)
    # Check exact closed-form Osborne solution r_i = c * sqrt(pi_i) on d-out-regular digraphs!
    r_exact = np.sqrt(pi_ne)
    r_exact /= math.exp(float(np.mean(np.log(r_exact))))
    assert float(np.max(np.abs(r_osb_ne - r_exact))) < 1e-11
    assert abs(float(np.sum(W_ne)) - 2.0) < 1e-12
    c2_pi_pred = float(pi_ne @ np.sum(D_ne == 2, axis=1).astype(float)) - 2.0
    b_ne = 12.0
    u_ne = math.exp(-b_ne)
    Sw_ne, _, _, _, _ = sinkhorn_newton(D_ne, b_ne, x=pi_ne, tol=1e-15)
    phi_ne = -float(np.sum(pi_ne * np.log(np.diag(Sw_ne) / pi_ne)))
    c2_pi_emp = (phi_ne - B_qd_and_rate(3, 2, b_ne)[0]) / (u_ne ** 2)
    assert abs(c2_pi_emp - c2_pi_pred) < 1e-4
    print(f"  [PASS] Exact non-Eulerian d-outreg pi-weighted O(u^2) SNC law on C7+clone_8v: "
          f"r_Osb=sqrt(pi), E_pi[|N2+|]-d={c2_pi_pred:+.6f} vs emp(b=12)={c2_pi_emp:+.6f}.")


def verify_trackB_section2_kills():
    print("\n" + "=" * 96)
    print("TRACK B2: THREE EXACT REFUTATIONS OF UNWEIGHTED MOONSHOT MAJORIZATION")
    print("=" * 96)

    # Kill B1: Non-Eulerian d-out-regular QFree(3) & QFree(4) refute BOTH Phi >= B_{q,d} AND Rate >= -B'_{q,d}
    for name, base_n, steps, q in [
        ("C7+clone_8v (q=3, 2-outreg)", 7, [1, 2], 3),
        ("C9+clone_10v (q=4, 2-outreg)", 9, [1, 2], 4),
    ]:
        A = build_clone_non_eulerian(base_n, steps)
        n = A.shape[0]
        d = len(steps)
        assert is_qfree(A, q) and np.all(A.sum(axis=1) == d) and not np.all(A.sum(axis=0) == d)
        D = shortest_path_matrix(A)
        _, A_bal = osborne_balance(A)
        osb_avg = float(np.sum(A_bal)) / n
        assert osb_avg < d - 0.04
        S2, _, _, _, _ = sinkhorn_newton(D, 2.0)
        phi2 = -float(np.mean(np.log(np.diag(S2))))
        B2, _ = B_qd_and_rate(q, d, 2.0)
        S4, _, _, _, _ = sinkhorn_newton(D, 4.0)
        rate4 = float(np.sum(S4 * D)) / n
        _, R4 = B_qd_and_rate(q, d, 4.0)
        assert phi2 - B2 < -0.0015 and rate4 - R4 < -0.0006
        print(f"  [KILLED B1] {name:<28}: osb_avg={osb_avg:.5f} < d={d}, Phi(2)-B={phi2-B2:+.6f}, Rate(4)-RB={rate4-R4:+.6f}")

    # Kill B2: Eulerian QFree(6) refutes pointwise Rate -Phi' >= -B'_{q, delta+}!
    A_e6 = blowup_unweighted(build_d21(2, 13), [1, 2, 1] * 13)
    assert is_qfree(A_e6, 6) and np.array_equal(A_e6.sum(axis=1), A_e6.sum(axis=0))
    D_e6 = shortest_path_matrix(A_e6)
    S_e6, _, _, _, _ = sinkhorn_newton(D_e6, 0.7)
    r_e6 = float(np.sum(S_e6 * D_e6)) / A_e6.shape[0]
    _, R_e6 = B_qd_and_rate(6, 8, 0.7)
    assert r_e6 - R_e6 < -0.004
    print(f"  [KILLED B2] Eul D21(2,13) (52v, Eul QF6, d_min=8): Rate(0.7)-RB = {r_e6 - R_e6:+.6f} < 0!")

    # Kill B3: Eulerian QFree(5) refutes average-degree Phi_Sink >= B_{q, d_avg}!
    A_e5 = blowup_unweighted(build_d21(2, 11), [1, 2, 1] * 11)
    assert is_qfree(A_e5, 5) and np.array_equal(A_e5.sum(axis=1), A_e5.sum(axis=0))
    D_e5 = shortest_path_matrix(A_e5)
    S_e5, _, _, _, _ = sinkhorn_newton(D_e5, 0.7)
    phi_e5 = -float(np.mean(np.log(np.diag(S_e5))))
    B_e5, _ = B_qd_and_rate(5, 8.5, 0.7)
    assert phi_e5 - B_e5 < -0.0029
    print(f"  [KILLED B3] Eul D21(2,11) (44v, Eul QF5, d_avg=8.5): Phi(0.7)-B_avg = {phi_e5 - B_e5:+.6f} < 0!")


def verify_trackB_section3_positive_and_repair():
    print("\n" + "=" * 96)
    print("TRACK B3: PROVED POSITIVE SINKHORN-DATG THEOREMS (B4-B6) & pi-WEIGHTED REPAIR AUDIT")
    print("=" * 96)

    # 1. Theorem B4 (Abelian Cayley All-beta Majorization via Kneser + Abel Summation):
    # Verify |B_m^+(0)| >= min(m, q)*d + 1 AND Phi >= B_{q,d} across 3,408 circulants (q=3..5, n<=23)!
    checked = 0
    for q in (3, 4, 5):
        for n in range(q + 1, 24):
            for d in range(2, (n - 1) // q + 1):
                if math.comb(n - 1, d) > 600:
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
                    row0 = D[0]
                    for m in range(1, q + 1):
                        assert int(np.sum(row0 <= m)) >= m * d + 1
                    for b in (0.0, 0.3, 1.0, 3.0):
                        phi = math.log(float(np.sum(np.exp(-b * row0))))
                        assert phi >= B_qd_and_rate(q, d, b)[0] - 1e-12
    print(f"  [PASS] Thm B4 (Kneser + Abel Summation): {checked}/{checked} Abelian circulants (q=3..5) satisfy |B_m^+|>=md+1 & Phi>=B_qd (0 viols).")

    # 2. Regular QFree(q) audit (non-circulant regular atoms, W_d^{(L)}, Cartesian products, blowups)
    reg_suite = [
        ("C4[C4] (q=3,d=5)", lex_sub(circulant(4, [1]), [circulant(4, [1])] * 4), 3),
        ("C5[C5] (q=4,d=6)", lex_sub(circulant(5, [1]), [circulant(5, [1])] * 5), 4),
        ("C4xC4 (q=3,d=2)", cart_prod(circulant(4, [1]), circulant(4, [1])), 3),
        ("C5xC5 (q=4,d=2)", cart_prod(circulant(5, [1]), circulant(5, [1])), 4),
        ("W_4^{(3)} (q=3,d=4)", build_Wd_L(4, 3), 3),
        ("W_5^{(3)} (q=4,d=5)", build_Wd_L(5, 3), 4),
        ("W43_s3_k3 (q=3,d=18)", build_w43_sec3(3, 1, 4, 2, 4), 3),
        ("W43_s4_k3 (q=3,d=5)", build_w43_sec4(3, 1, 5, 2), 3),
    ]
    for name, A, q in reg_suite:
        d = int(np.min(A.sum(axis=1)))
        assert np.all(A.sum(axis=1) == d) and np.all(A.sum(axis=0) == d) and is_qfree(A, q)
        D = shortest_path_matrix(A)
        for b in (0.0, 0.3, 1.0, 3.0):
            S, _, _, _, _ = sinkhorn_newton(D, b)
            phi = -float(np.mean(np.log(np.diag(S))))
            assert phi >= B_qd_and_rate(q, d, b)[0] - 1e-11, f"Regular fail {name}"
    print(f"  [PASS] Regular QFree(q) suite ({len(reg_suite)}/{len(reg_suite)} incl. W43 §§3-4, W_d^(L), blowups): 0 violations.")

    # 3. Theorem B5 & B6 (pi-Weighted Sinkhorn Repair):
    # - Universal 1-step & Osborne bound: Phi_pi(beta) >= log(1 + d_geom(pi) e^{-beta}), c1_Osb(D,pi) >= d_geom(pi) >= d
    # - Unconditional q=2 Renyi-2 entropy: H(pi) >= H_2(pi) >= log(2d + 1)
    # - Unconditional diameter-2 / tournament all-beta closure via time-reversal P*: Phi_pi(beta) >= B_{2, d_geom}(beta)
    # - Unconditional q-shortcut-free all-beta closure & exact shortcut-ambiguity master formula!
    # Build TT_{2d} + G_d (q=2), skewed tournaments (q=2), C_4[I_2, I_3, I_2, I_3] (q=3 shortcut-free!), and all Kill B1/B2/B3 graphs!
    def build_tt_fb(d):
        m_sz = 2 * d
        n = m_sz + d
        A = np.zeros((n, n), dtype=np.int8)
        for i in range(m_sz):
            for j in range(i + 1, m_sz):
                A[i, j] = 1
        for i in range(d, m_sz):
            for k in range(d - (m_sz - 1 - i)):
                A[i, m_sz + k] = 1
        for g in range(d):
            for j in range(d):
                A[m_sz + g, j] = 1
        return A

    # Genuine irregular diameter-2 strongly connected tournament (n=8, d=3, degs in {3,4})
    T8 = np.zeros((8, 8), dtype=np.int8)
    T8[:7, :7] = circulant(7, [1, 2, 3])
    for u in (0, 2, 4, 6):
        T8[u, 7] = 1
    for v in (1, 3, 5):
        T8[7, v] = 1
    assert int(np.max(shortest_path_matrix(T8))) == 2

    # 3-shortcut-free irregular QFree(3) graph: C_4[I_2, I_3, I_2, I_3] (n=10, d=2, NO shortcuts!)
    A_sf3 = lex_sub(circulant(4, [1]), [np.zeros((s, s), dtype=np.int8) for s in (2, 3, 2, 3)])

    pi_suite = [
        ("C7+clone_8v (Kill B1)", build_clone_non_eulerian(7, [1, 2]), 3, False),
        ("C9+clone_10v (Kill B1)", build_clone_non_eulerian(9, [1, 2]), 4, False),
        ("Eul D21(2,13) (Kill B2)", blowup_unweighted(build_d21(2, 13), [1, 2, 1] * 13), 6, False),
        ("Eul D21(2,11) (Kill B3)", blowup_unweighted(build_d21(2, 11), [1, 2, 1] * 11), 5, False),
        ("TT_8+G_4 (q=2, irreg)", build_tt_fb(4), 2, False),
        ("T8_diam2 (q=2, diam2)", T8, 2, False),
        ("C4[I2,I3,I2,I3] (3-SF)", A_sf3, 3, True),
        ("C15^{1,2,4,8} (q=3)", circulant(15, [1, 2, 4, 8]), 3, False),
        ("D21(1,4)_12v (q=3)", build_d21(1, 4), 3, False),
        ("D21_60v (q=3, irreg)", build_d21_60v(), 3, False),
        ("D30_144v (q=3, prime)", build_144v_prime_nodom(), 3, False),
        ("C7_sep3_15v (q=3)", cd_twist(7, [(0, 1, 3), (3, 4, 3)]), 3, False),
        ("W43_sec5_k2 (q=2)", build_w43_sec5(2, 2, 1, "backward"), 2, False),
    ]
    for name, A, q, is_sf in pi_suite:
        n = A.shape[0]
        d = int(np.min(A.sum(axis=1)))
        D = shortest_path_matrix(A)
        pi = stationary_pi(A)
        H1 = -float(np.sum(pi * np.log(pi)))
        H2 = -math.log(float(np.sum(pi * pi)))
        d_geom = math.exp(float(np.sum(pi * np.log(A.sum(axis=1)))))
        _, W_bal = osborne_balance(A, x=pi)
        c1_osb = float(np.sum(W_bal))
        assert c1_osb >= d_geom - 1e-11 and d_geom >= d - 1e-12
        if q == 2:
            assert H1 >= H2 - 1e-12 and H2 >= math.log(2 * d + 1) - 1e-12
        min_gap = 1e9
        for b in (0.0, 0.3, 1.0, 2.5, 5.0):
            Sw, _, _, _, _ = sinkhorn_newton(D, b, x=pi)
            phi_pi = -float(np.sum(pi * np.log(np.diag(Sw) / pi)))
            # Universal 1-step floor
            assert phi_pi >= math.log(1.0 + d_geom * math.exp(-b)) - 1e-11
            # Full benchmark B_{q, d}
            gap = phi_pi - B_qd_and_rate(q, d, b)[0]
            min_gap = min(min_gap, gap)
            assert gap >= -1e-11, f"pi-Sinkhorn fail on {name} at b={b}: {gap}"
            # If diameter 2 or q-shortcut-free, even B_{q, d_geom} holds!
            if (q == 2 and int(np.max(D)) == 2) or is_sf:
                assert phi_pi >= B_qd_and_rate(q, d_geom, b)[0] - 1e-11
        # Verify exact Shortcut-Ambiguity Master Formula at beta=1.0
        P_rw = A.astype(float) / A.sum(axis=1, keepdims=True)
        b_chk = 1.0
        Z_q = 1.0 + d_geom * sum(math.exp(-m * b_chk) for m in range(1, q + 1))
        cs = [1.0 / Z_q] + [d_geom * math.exp(-m * b_chk) / Z_q for m in range(1, q + 1)]
        P_pows = [np.eye(n)]
        for _ in range(q):
            P_pows.append(P_pows[-1] @ P_rw)
        Q_mix = sum(cs[m] * P_pows[m] for m in range(q + 1))
        # Compute H(X_m | X_0), H(X_T | X_0), H(T | X_0, X_T)
        H_m = []
        for m in range(1, q + 1):
            Pm = P_pows[m]
            hm = float(np.sum(pi * (-np.sum(np.where(Pm > 0, Pm * np.log(np.maximum(Pm, 1e-300)), 0.0), axis=1))))
            assert hm >= math.log(d_geom) - 1e-12
            H_m.append(hm)
        H_XT = float(np.sum(pi * (-np.sum(np.where(Q_mix > 0, Q_mix * np.log(np.maximum(Q_mix, 1e-300)), 0.0), axis=1))))
        H_c = -sum(c * math.log(c) for c in cs)
        H_T_given = H_c + sum(cs[m] * H_m[m - 1] for m in range(1, q + 1)) - H_XT
        assert H_T_given >= -1e-12
        if is_sf:
            assert abs(H_T_given) < 1e-12
        Sw1, _, _, _, _ = sinkhorn_newton(D, b_chk, x=pi)
        phi1 = -float(np.sum(pi * np.log(np.diag(Sw1) / pi)))
        master_rhs = (math.log(Z_q)
                      + sum(cs[m] * (H_m[m - 1] - math.log(d_geom)) for m in range(1, q + 1))
                      - H_T_given)
        assert phi1 >= master_rhs - 1e-11
        print(f"  [PASS] {name:<26}: c1_Osb={c1_osb:.3f}>=dg={d_geom:.3f}, H(pi)={H1:.4f}, "
              f"min(Phi_pi-B)={min_gap:+.5f}, H(T|X0,XT)={H_T_given:.4f}")

    # 4. Deterministic SA search trying to break pi-weighted Sinkhorn majorization on irregular QFree(3) (n=11, d>=3)
    rng = np.random.default_rng(20260409)
    A_cur = build_clone_non_eulerian(10, [1, 2, 3])
    best_gap = 1e9
    sa_evals = 0
    for _ in range(180):
        u = int(rng.integers(0, 11))
        outs = np.flatnonzero(A_cur[u])
        if len(outs) <= 3:
            # redirect an arc
            v_old = int(outs[rng.integers(0, len(outs))])
            cands = [w for w in range(11) if w != u and A_cur[u, w] == 0 and A_cur[w, u] == 0]
            if not cands:
                continue
            v_new = int(cands[rng.integers(0, len(cands))])
            A_try = A_cur.copy()
            A_try[u, v_old] = 0
            A_try[u, v_new] = 1
        else:
            v_old = int(outs[rng.integers(0, len(outs))])
            A_try = A_cur.copy()
            A_try[u, v_old] = 0
        if not is_qfree(A_try, 3) or int(np.min(A_try.sum(axis=1))) < 3:
            continue
        D_try = shortest_path_matrix(A_try)
        if np.any(D_try < 0):
            continue
        pi_try = stationary_pi(A_try)
        sa_evals += 1
        gaps_b = []
        for b in (0.0, 0.5, 2.0):
            Sw, _, _, _, _ = sinkhorn_newton(D_try, b, x=pi_try, tol=1e-11)
            phi_pi = -float(np.sum(pi_try * np.log(np.diag(Sw) / pi_try)))
            gaps_b.append(phi_pi - B_qd_and_rate(3, 3, b)[0])
        gmin = min(gaps_b)
        assert gmin >= -1e-10
        if gmin < best_gap + 0.01:
            A_cur = A_try
            if gmin < best_gap:
                best_gap = gmin
    print(f"  [PASS] Deterministic Track B SA (n=11 irreg QFree(3), d>=3): {sa_evals} valid evals, min(Phi_pi-B)={best_gap:+.5f} >= 0 (0 viols).")


def main():
    t0 = time.time()
    verify_trackA_section1_and_2()
    verify_trackA_section3_and_4()
    verify_trackB_section1_foundations()
    verify_trackB_section2_kills()
    verify_trackB_section3_positive_and_repair()
    print("\n" + "=" * 96)
    print(f"ALL SLOT 8 VERIFICATION CHECKS PASSED (EXIT=0, 0 WARNINGS) in {time.time() - t0:.2f}s")
    print("=" * 96)


if __name__ == "__main__":
    main()
