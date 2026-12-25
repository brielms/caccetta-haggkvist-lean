#!/usr/bin/env python3
"""
Wave 12 Slot 1A (Target 1 — Angle A):
Non-Stationary / k-Periodic Variational Mixing & Ruthless Irregular Stress-Test
for pi-Weighted Sinkhorn Conjecture B6 and its Exact Gibbs-Perron Repair B6-Max.

Run from repository root:
  python -u -B -W error research/dag_ch/wave12_t1a_sinkhorn_nonstat_time/verify_t1a_sinkhorn_nonstat.py

Zero external file I/O. Single-threaded deterministic NumPy/SciPy + exact fractions.Fraction
and arbitrary-precision integer certificates. Exits 0 with 0 warnings.
"""

from collections import deque
from fractions import Fraction
from itertools import permutations
import math
import time
import numpy as np
from scipy.integrate import quad
from scipy.optimize import linear_sum_assignment, linprog

np.seterr(all="raise")


# =============================================================================
# 0. Core Digraph, Distance, Stationary, Osborne, Sinkhorn, & Gibbs-Perron Tools
# =============================================================================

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


def stationary_pi(A):
    P = A.astype(float) / A.sum(axis=1, keepdims=True)
    evals, evecs = np.linalg.eig(P.T)
    idx = int(np.argmin(np.abs(evals - 1.0)))
    pi = np.abs(evecs[:, idx].real)
    return pi / np.sum(pi)


def parry_pi_me(A):
    Af = A.astype(float)
    evals, rvecs = np.linalg.eig(Af)
    rho = float(np.max(evals.real))
    ri = int(np.argmax(evals.real))
    r = np.abs(rvecs[:, ri].real)
    evals_l, lvecs = np.linalg.eig(Af.T)
    li = int(np.argmin(np.abs(evals_l - rho)))
    l = np.abs(lvecs[:, li].real)
    x = l * r
    return x / np.sum(x)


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


def osborne_marginal(A):
    _, W_bal = osborne_balance(A)
    x = W_bal.sum(axis=1)
    return x / np.sum(x)


def sinkhorn_newton(D, beta, x, tol=1e-12, max_iter=70):
    n = D.shape[0]
    xv = np.asarray(x, dtype=float)
    log_x = np.log(xv)
    if beta == 0.0:
        S = np.outer(xv, xv)
        return S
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
        gu = r_sum - xv
        gv = c_sum - xv
        if max(float(np.max(np.abs(gu))), float(np.max(np.abs(gv)))) < tol:
            break
        H = np.zeros((2 * n, 2 * n), dtype=float)
        H[:n, :n] = np.diag(r_sum)
        H[n:, n:] = np.diag(c_sum)
        H[:n, n:] = S
        H[n:, :n] = S.T
        H[n, n] += float(xv[0])
        try:
            step = np.linalg.solve(H, -np.concatenate([gu, gv]))
        except np.linalg.LinAlgError:
            step = np.linalg.solve(H + 1e-10 * np.eye(2 * n), -np.concatenate([gu, gv]))
        du, dv = step[:n], step[n:]
        f0 = dual_obj(u, v)
        slope = float(np.dot(gu, du) + np.dot(gv, dv))
        alpha = 1.0
        while alpha > 1e-12:
            un, vn = u + alpha * du, v + alpha * dv
            if float(np.max(M + un[:, None] + vn[None, :])) < 500.0:
                if dual_obj(un, vn) <= f0 + 1e-4 * alpha * slope + 1e-14 * abs(f0):
                    u, v = un, vn
                    break
            alpha *= 0.5
        sh = 0.5 * (float(np.mean(u)) - float(np.mean(v)))
        u -= sh
        v += sh
    return np.exp(M + u[:, None] + v[None, :])


def phi_sink(D, beta, x):
    S = sinkhorn_newton(D, beta, x=x)
    return -float(np.sum(x * np.log(np.diag(S) / x)))


def gibbs_perron(D, beta, tol=1e-14, max_iter=500):
    """Return (rho, a, b, x_star, S_star) for positive Gibbs kernel K_ij = exp(-beta * D_ij).
    Uses shifted kernel K - I so spectral gap stays O(1) even at large beta (e.g. beta = 12)."""
    n = D.shape[0]
    K = np.exp(-beta * D.astype(float))
    if beta == 0.0:
        a = np.ones(n, dtype=float) / n
        b = np.ones(n, dtype=float)
        return float(n), a, b, a.copy(), np.full((n, n), 1.0 / (n * n), dtype=float)
    K_off = K - np.eye(n, dtype=float)
    # Power iteration on K_off + tiny shift (ensures primitive & nonnegative with O(1) gap!)
    shift = 0.05 * float(np.mean(K_off.sum(axis=1)))
    M = K_off + shift * np.eye(n, dtype=float)
    b = np.ones(n, dtype=float) / math.sqrt(n)
    for _ in range(max_iter):
        w = M @ b
        lam = float(np.linalg.norm(w))
        bn = w / lam
        if float(np.max(np.abs(bn - b))) < tol:
            b = bn
            break
        b = bn
    # Exact Rayleigh quotient on K_off to avoid catastrophic cancellation with 1.0 at large beta!
    lam_off = float(np.dot(b, K_off @ b)) / float(np.dot(b, b))
    rho = 1.0 + lam_off
    a = np.ones(n, dtype=float) / math.sqrt(n)
    for _ in range(max_iter):
        w = M.T @ a
        an = w / float(np.linalg.norm(w))
        if float(np.max(np.abs(an - a))) < tol:
            a = an
            break
        a = an
    ab = float(np.dot(a, b))
    a /= ab
    x_star = a * b
    S_star = (a[:, None] * K * b[None, :]) / rho
    return rho, a, b, x_star, S_star


def log_rho_gibbs(D, beta):
    rho, _, _, _, _ = gibbs_perron(D, beta)
    return math.log(rho)


def B_qd(q, d, beta):
    return math.log(1.0 + d * sum(math.exp(-m * beta) for m in range(1, q + 1)))


# =============================================================================
# 1. Digraph Builders (L_{q, k}, Historical Walls, Non-Abelian Groups)
# =============================================================================

def circulant(n, steps):
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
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


def build_L_qk(q, k):
    """Exact 2k-out-regular QFree(q) digraph L_{q, k} = LayeredTop(q, 1, 2k) of order 2(q+1)k."""
    h = q + 1
    N = 2 * k
    n = h * N
    A = np.zeros((n, n), dtype=np.int8)
    for a in range(h):
        b = (a + 1) % h
        for i in range(N):
            u = a * N + i
            if i < k:
                for j in range(k, N):
                    A[u, a * N + j] = 1
                    A[u, b * N + j] = 1
            else:
                for j in range(i + 1, N):
                    A[u, a * N + j] = 1
                    A[u, b * N + j] = 1
                for j in range(N - 1 - i, i + 1):
                    A[u, b * N + j] = 1
    return A


def build_clone_non_eulerian(base_n, steps):
    base = circulant(base_n, steps)
    A = np.zeros((base_n + 1, base_n + 1), dtype=np.int8)
    A[:base_n, :base_n] = base
    for s in steps:
        A[base_n, s % base_n] = 1
    src = (base_n - steps[-1]) % base_n
    A[src, 0] = 0
    A[src, base_n] = 1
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


def stair_graph(s, c, d_p, m, h):
    N = s * h
    A = np.zeros((N, N), dtype=np.int8)
    for z in range(h):
        for i in range(s):
            u = z * s + i
            for j in range(s):
                if 0 < j - i <= c:
                    A[u, z * s + j] = 1
                if j - i < d_p:
                    for r in range(1, m + 1):
                        A[u, ((z + r) % h) * s + j] = 1
    return A


def build_Wd_L(d, L):
    blocks = [np.zeros((d - 1, d - 1), dtype=np.int8) if i % 2 == 0 else circulant(d, [1]) for i in range(2 * L)]
    return lex_sub(circulant(2 * L, [1]), blocks)


def build_T11_obs():
    A = np.zeros((11, 11), dtype=np.int8)
    u = 0
    A_s, R1, B2, R2 = [1, 2, 3], [4, 5], [6, 7, 8], [9, 10]
    for x in A_s + R1:
        A[u, x] = 1
    for x in B2 + R2:
        A[x, u] = 1
    for i in range(3):
        A[A_s[i], A_s[(i + 1) % 3]] = 1
        A[B2[i], B2[(i + 1) % 3]] = 1
    for a in A_s:
        for r in R1 + R2:
            A[a, r] = 1
    for b in B2:
        for a in A_s:
            A[b, a] = 1
    for r in R1 + R2:
        for b in B2:
            A[r, b] = 1
    for a, b in [(4, 5), (4, 9), (10, 4), (5, 9), (5, 10), (9, 10)]:
        A[a, b] = 1
    return A


def build_w43_sharp(k, r, a, h):
    d = a + r
    cur = 0

    def mk(sz):
        nonlocal cur
        res = list(range(cur, cur + sz))
        cur += sz
        return res

    w = [mk(d) for _ in range(k + 1)]
    x = [mk(r) for _ in range(k)]
    z = [mk(a)] + [mk(a + 1) for _ in range(k - 2)] + [mk(a - k + 2 - h)]
    N = cur
    A = np.zeros((N, N), dtype=np.int8)

    def join(xs, ys):
        for u in xs:
            for v in ys:
                A[u, v] = 1

    def internal(blk, q_in):
        m = len(blk)
        for i, u in enumerate(blk):
            for step in range(1, q_in + 1):
                A[u, blk[(i + step) % m]] = 1

    rr, other = w[0][:r], w[0][r:]
    for left, right in zip(w, w[1:]):
        join(left, right)
    for left, right in zip(x, x[1:] + [rr]):
        join(left, right)
        join(left, z[0])
    for i, blk in enumerate(z):
        q_in = r - int(i == 0 or (i == k - 1 and k >= 3))
        internal(blk, q_in)
        if i == k - 1:
            break
        if 1 <= i <= k - 3:
            for j, u in enumerate(blk):
                for l_idx, v in enumerate(z[i + 1]):
                    if l_idx != j:
                        A[u, v] = 1
        else:
            join(blk, z[i + 1])
    p = h + (1 if k == 2 else k - 2)
    for i, u in enumerate(z[-2]):
        for j in range(p):
            A[u, rr[(p * i + j) % r]] = 1
    for i, u in enumerate(z[-1]):
        for j, v in enumerate(other):
            if k != 2 or j != i:
                A[u, v] = 1
        A[u, rr[i % r]] = 1
    in_deg = [int(A[:, v].sum()) for v in range(N)]
    demands = [(v, d - in_deg[v]) for blk in x + [z[0], w[0]] for v in blk]
    cursor = 0
    for v, slots in demands:
        for j in range(slots):
            A[w[-1][(cursor + j) % d], v] = 1
        cursor += slots
    return A


def build_w43_sec3(k, v, r, ell, M):
    blocks = [
        np.zeros((r - v, r - v), dtype=np.int8) if i % 2 == 0 else circulant(r, range(1, v + 1))
        for i in range(2 * ell)
    ]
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


def build_w43_sec5(k=2, b_star=2):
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
    a_sizes = [L_val + xi for xi in x]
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
    for j in range(1, b_star + 1):
        src = (-j) % N
        A[offs[src]:offs[src] + a_sizes[src], z_idx] = 1
    A[z_idx, offs[0]:offs[0] + a_sizes[0]] = 1
    return A


# Group multiplication tables for Section 3 (Non-Abelian Cayley)
def group_semidirect_Zp_Zr(p, r, mult):
    elems = [(a, b) for b in range(r) for a in range(p)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = np.zeros((n, n), dtype=np.int32)
    for i, (a, b) in enumerate(elems):
        mb = pow(mult, b, p)
        for j, (c, d) in enumerate(elems):
            mul[i, j] = idx[((a + mb * c) % p, (b + d) % r)]
    return mul


def group_sym(m, alt=False):
    perms = list(permutations(range(m)))
    if alt:
        perms = [
            p for p in perms
            if sum(p[i] > p[j] for i in range(m) for j in range(i + 1, m)) % 2 == 0
        ]
    idx = {p: i for i, p in enumerate(perms)}
    n = len(perms)
    mul = np.zeros((n, n), dtype=np.int32)
    for i, p in enumerate(perms):
        for j, q in enumerate(perms):
            mul[i, j] = idx[tuple(p[q[k]] for k in range(m))]
    return mul


def group_dicyclic(m):
    elems = [(i, j) for j in range(2) for i in range(2 * m)]
    idx = {e: k for k, e in enumerate(elems)}
    n = 4 * m
    mul = np.zeros((n, n), dtype=np.int32)
    for pi_i, (i1, j1) in enumerate(elems):
        for pj_i, (i2, j2) in enumerate(elems):
            if j1 == 0:
                res = ((i1 + i2) % (2 * m), j2)
            else:
                res = ((i1 - i2) % (2 * m), 1) if j2 == 0 else ((i1 - i2 + m) % (2 * m), 0)
            mul[pi_i, pj_i] = idx[res]
    return mul


def group_heisenberg_Z3():
    elems = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    idx = {e: i for i, e in enumerate(elems)}
    n = 27
    mul = np.zeros((n, n), dtype=np.int32)
    for i, (x1, y1, z1) in enumerate(elems):
        for j, (x2, y2, z2) in enumerate(elems):
            mul[i, j] = idx[((x1 + x2) % 3, (y1 + y2) % 3, (z1 + z2 + x1 * y2) % 3)]
    return mul


# =============================================================================
# Section 1: Disproof of Conj B6 (Thm 1A) & Universal Fixed-Marginal No-Go (Thm 1B)
# =============================================================================

def verify_section1_disproof_and_nogo():
    print("=" * 96)
    print("SECTION 1: EXACT DISPROOF OF CONJ B6 (ALL q >= 4) & UNIVERSAL FIXED-MARGINAL NO-GO (THM 1A-1B)")
    print("=" * 96)

    # 1A. Exact Fraction verification of closed-form stationary distribution p^(k) on L_{q, k}
    for k in range(1, 10):
        N = 2 * k
        P = [[Fraction(0) for _ in range(N)] for _ in range(N)]
        for i in range(N):
            if i < k:
                for j in range(k, N):
                    P[i][j] = Fraction(2, N)
            else:
                for j in range(i + 1, N):
                    P[i][j] = Fraction(2, N)
                for j in range(N - 1 - i, i + 1):
                    P[i][j] = Fraction(1, N)
            assert sum(P[i]) == 1

        p = [Fraction(1, k) * (1 - Fraction(2 * k, 2 * k + 1) ** (j + 1)) for j in range(k)] + [
            Fraction(2, 2 * k + 1) * (Fraction(2 * k, 2 * k + 1) ** (N - 1 - j)) for j in range(k, N)
        ]
        assert sum(p) == 1
        for j in range(N):
            assert sum(p[i] * P[i][j] for i in range(N)) == p[j]

        if k == 4:
            # ZERO-FLOAT EXACT INTEGER CERTIFICATE PROVING H(pi(L_{q, 4})) < log(8q + 1) FOR ALL q >= 5!
            D_den = 1
            for pj in p:
                D_den = math.lcm(D_den, pj.denominator)
            Ns = [int(pj * D_den) for pj in p]
            assert D_den == 26244 and Ns == [729, 1377, 1953, 2465, 4096, 4608, 5184, 5832]
            assert sum(Ns) == D_den
            lhs = pow(6 * D_den, D_den)
            rhs = pow(41, D_den)
            for nj in Ns:
                rhs *= pow(nj, nj)
            assert lhs < rhs
            print(f"  [DISPROVED ALL q>=5 AT beta=0] Zero-float exact integer cert on L_{{q,4}} (D={D_den}):")
            print(f"    6^D * D^D < 41^D * prod(N_j^N_j) ({rhs.bit_length() - lhs.bit_length()} strict bits margin)!")
            print(f"    => H(pi(L_{{q,4}})) < log(8q + 1) = B_{{q,8}}(0) for EVERY integer q >= 5!")

    # Exact continuous-limit ODE integral Delta_* = int_0^1 p_inf(s) log p_inf(s) ds > log(6/5)
    def p_inf(s):
        return 2.0 * (1.0 - math.exp(-s)) if s <= 0.5 else 2.0 * math.exp(s - 1.0)

    mass_chk, _ = quad(p_inf, 0.0, 1.0, epsabs=1e-12, epsrel=1e-12)
    assert abs(mass_chk - 1.0) < 1e-12
    delta_star, _ = quad(lambda s: p_inf(s) * math.log(p_inf(s)) if s > 0 else 0.0, 0.0, 1.0, epsabs=1e-12, epsrel=1e-12)
    assert delta_star > math.log(6.0 / 5.0) + 0.032
    print(f"  [PASS] Continuous-limit exact ODE density p_inf(s): int p_inf = {mass_chk:.12f}, "
          f"Delta_* = {delta_star:.7f} > log(6/5) = {math.log(6.0/5.0):.7f}.")

    # Direct full-matrix Sinkhorn verification of finite refutation witnesses L_{5,4}, L_{5,6}, L_{4,7}, L_{4,8}
    witnesses = [
        ("L_{5,4} (48v, q=5, d=8)", 5, 4, [0.0, 0.2, 0.4, 2.0, 4.0]),
        ("L_{5,6} (72v, q=5, d=12)", 5, 6, [0.0, 0.2, 0.4, 2.0, 4.0]),
        ("L_{4,7} (70v, q=4, d=14)", 4, 7, [0.0, 0.3, 0.4, 0.5, 2.0]),
        ("L_{4,8} (80v, q=4, d=16)", 4, 8, [0.0, 0.2, 0.4, 0.5, 2.0]),
    ]
    for name, q, k, bs in witnesses:
        A = build_L_qk(q, k)
        d = 2 * k
        assert np.all(A.sum(axis=1) == d) and is_qfree(A, q)
        D = shortest_path_matrix(A)
        assert not np.any(D < 0)
        pi = stationary_pi(A)
        gaps = [(b, phi_sink(D, b, pi) - B_qd(q, d, b)) for b in bs]
        mb, mv = min(gaps, key=lambda t: t[1])
        assert mv < -0.0007
        print(f"  [KILLED B6] {name:<25}: min(Phi_pi - B) = {mv:+.6f} at beta={mb} | "
              + " ".join(f"b={b}:{v:+.5f}" for b, v in gaps[:4]))

    # 1B. Universal Fixed-Marginal No-Go Audit across ALL 6 fixed marginals
    print("  --- Theorem 1B: Universal Fixed-Marginal No-Go Audit (c_1^Osb(D, x) <= d, eq iff x = pi) ---")
    nogo_graphs = [
        ("C7+clone_8v (q=3)", build_clone_non_eulerian(7, [1, 2]), 3),
        ("L_{5,4} (48v, q=5)", build_L_qk(5, 4), 5),
        ("L_{4,8} (80v, q=4)", build_L_qk(4, 8), 4),
    ]
    b_nogo = [0.0, 0.2, 0.4, 2.0, 4.0]
    for name, A, q in nogo_graphs:
        n = A.shape[0]
        d = int(A.sum(axis=1)[0])
        assert np.all(A.sum(axis=1) == d)
        D = shortest_path_matrix(A)
        unif = np.ones(n) / n
        pi = stationary_pi(A)
        pi_me = parry_pi_me(A)
        pi_rev = stationary_pi(A.T)
        x_osb = osborne_marginal(A)
        x_geo = np.sqrt(pi * pi_rev)
        x_geo /= np.sum(x_geo)
        # Verify pi_ME == pi on every d-out-regular digraph!
        assert float(np.max(np.abs(pi - pi_me))) < 1e-11
        margs = [("Unif", unif), ("pi_RW", pi), ("pi_ME", pi_me), ("x_Osb", x_osb), ("pi_rev", pi_rev), ("geo", x_geo)]
        all_fail = True
        summary = []
        for mlbl, xm in margs:
            _, Wb = osborne_balance(A, x=xm)
            c1 = float(np.sum(Wb))
            if mlbl in ("pi_RW", "pi_ME"):
                assert abs(c1 - d) < 1e-11
            else:
                assert c1 < d - 1e-6, f"Expected strict c1 < d for {mlbl} on {name}"
            mg = min(phi_sink(D, b, xm) - B_qd(q, d, b) for b in b_nogo)
            if mg >= -1e-9:
                all_fail = False
            summary.append(f"{mlbl}:{mg:+.5f}(c1={c1:.3f})")
        if name.startswith("L_"):
            assert all_fail, f"Expected all 6 fixed marginals to fail on {name}!"
        print(f"    {name:<19}: " + ", ".join(summary))


# =============================================================================
# Section 2: Exact Gibbs-Perron Identity (Thm 1C) & Ruthless B6-Max Kill-Test
# =============================================================================

def verify_section2_gibbs_perron_and_walls():
    print("\n" + "=" * 96)
    print("SECTION 2: EXACT GIBBS-PERRON IDENTITY max_x Phi_Sink = log rho(K(beta)) & FULL WALL AUDIT")
    print("=" * 96)

    # 2A. Exact variational, KL, Osborne/SNC O(u^2), and thermodynamic log(n) conservation checks!
    for name, A, q in [
        ("C7+clone_8v (q=3, 2-outreg)", build_clone_non_eulerian(7, [1, 2]), 3),
        ("D21(1,4) (12v, irreg QF3)", build_d21(1, 4), 3),
        ("L_{5,4} (48v, 8-outreg QF5)", build_L_qk(5, 4), 5),
    ]:
        n = A.shape[0]
        D = shortest_path_matrix(A)
        b0 = 0.7
        rho, a, b, x_star, S_star = gibbs_perron(D, b0)
        # Check S_star is exact Sinkhorn scaling for x_star with constant S_ii / x_i = 1 / rho!
        assert float(np.max(np.abs(S_star.sum(axis=1) - x_star))) < 1e-12
        assert float(np.max(np.abs(S_star.sum(axis=0) - x_star))) < 1e-12
        assert float(np.max(np.abs(np.diag(S_star) / x_star - 1.0 / rho))) < 1e-12
        phi_xstar = phi_sink(D, b0, x_star)
        assert abs(phi_xstar - math.log(rho)) < 1e-12
        # Check exact KL remainder for arbitrary stationary (pi, P_rw)!
        pi = stationary_pi(A)
        P_rw = A.astype(float) / A.sum(axis=1, keepdims=True)
        Q_star = S_star / x_star[:, None]
        H_P = -np.sum(np.where(P_rw > 0, P_rw * np.log(np.maximum(P_rw, 1e-300)), 0.0), axis=1)
        val_P = float(np.sum(pi * (H_P - b0 * np.sum(P_rw * D, axis=1))))
        kl_P = float(np.sum(np.where(P_rw > 0, (pi[:, None] * P_rw) * np.log(np.maximum(P_rw, 1e-300) / Q_star), 0.0)))
        assert abs((math.log(rho) - val_P) - kl_P) < 1e-12 and kl_P >= -1e-14
        # Check Phi_Sink(D, x; b0) <= log rho(K(b0)) at x = pi and x = unif
        assert phi_sink(D, b0, pi) <= math.log(rho) + 1e-12
        assert phi_sink(D, b0, np.ones(n) / n) <= math.log(rho) + 1e-12
        # Check exact thermodynamic conservation: int_0^inf sum S*_ij D_ij d_beta = log(n) (on small graphs)
        err_int_str = ""
        if n <= 12:
            val_int, _ = quad(lambda bt: float(np.sum(gibbs_perron(D, bt)[4] * D)), 0.0, 22.0, epsabs=1e-8, epsrel=1e-8, limit=80)
            # Tail integral: rho(A) * exp(-22)
            rho_A = float(np.max(np.linalg.eigvals(A.astype(float)).real))
            val_int += rho_A * math.exp(-22.0)
            err_int = abs(val_int - math.log(n))
            assert err_int < 1e-6
            err_int_str = f", int_err={err_int:.2e}"
        # Check exact O(u^2) Stationary SNC perturbation on C7+clone_8v!
        snc_str = ""
        if name.startswith("C7+clone"):
            b_hi = 11.0
            u_hi = math.exp(-b_hi)
            rho_hi, _, _, _, _ = gibbs_perron(D, b_hi)
            n2_pred = float(pi @ np.sum(D == 2, axis=1).astype(float))
            n2_emp = (rho_hi - 1.0 - 2.0 * u_hi) / (u_hi * u_hi)
            assert abs(n2_emp - n2_pred) < 1e-3
            snc_str = f", O(u^2) SNC={n2_pred:.5f} vs emp={n2_emp:.5f}"
        print(f"  [PASS] Thm 1C on {name:<28}: log(rho)={math.log(rho):.6f}, exact KL={kl_P:+.5f}{err_int_str}{snc_str}")

    # 2B. Complete Wall Benchmark Suite (L_{q,k} killers, D42, W43 §§2-5, W34, W40, multiscale C5[C5], F3[F3])
    print("  --- Complete Wall Benchmark Suite (Conj B6 [x=pi] vs Repaired Conj B6-Max [log rho(K)]) ---")
    wall_suite = [
        ("L_{5,4} (48v, q=5, B6-KILL)", build_L_qk(5, 4), 5),
        ("L_{5,6} (72v, q=5, B6-KILL)", build_L_qk(5, 6), 5),
        ("L_{4,7} (70v, q=4, B6-KILL)", build_L_qk(4, 7), 4),
        ("L_{4,8} (80v, q=4, B6-KILL)", build_L_qk(4, 8), 4),
        ("Eul D21(2,13) (52v, q=6)", blowup_unweighted(build_d21(2, 13), [1, 2, 1] * 13), 6),
        ("Eul D21(2,11) (44v, q=5)", blowup_unweighted(build_d21(2, 11), [1, 2, 1] * 11), 5),
        ("D42 stair 135v (q=7)", stair_graph(9, 4, 5, 2, 15), 7),
        ("D42 stair 85v (q=8)", stair_graph(5, 2, 3, 2, 17), 8),
        ("D42 D21(3,28) 84v (q=9)", build_d21(3, 28), 9),
        ("W43 §2 sharp 122v (q=2)", build_w43_sharp(2, 6, 19, 3), 2),
        ("W43 §3 uncross 40v (q=2)", build_w43_sec3(2, 1, 3, 2, 4), 2),
        ("W43 §4 tiny 44v (q=2)", build_w43_sec4(2, 1, 4, 2), 2),
        ("W43 §5 portal 41v (q=2)", build_w43_sec5(2, 2), 2),
        ("W34 W_3^(3) 15v (q=2)", build_Wd_L(3, 3), 2),
        ("W34 W_4^(3) 21v (q=3)", build_Wd_L(4, 3), 3),
        ("W34 W_5^(3) 27v (q=4)", build_Wd_L(5, 3), 4),
        ("W40 T11_obs 11v (q=2)", build_T11_obs(), 2),
        ("C5[C5] 25v (q=4)", lex_sub(circulant(5, [1]), [circulant(5, [1])] * 5), 4),
        ("C7^{1,2}[C7^{1,2}] 49v (q=3)", lex_sub(circulant(7, [1, 2]), [circulant(7, [1, 2])] * 7), 3),
        ("F3[F3]=C10[C10] 100v (q=3)", lex_sub(circulant(10, [1, 2, 3]), [circulant(10, [1, 2, 3])] * 10), 3),
    ]
    for name, A, q in wall_suite:
        n = A.shape[0]
        d = int(np.min(A.sum(axis=1)))
        assert is_qfree(A, q), f"Not QFree({q}): {name}"
        D = shortest_path_matrix(A)
        assert not np.any(D < 0), f"Not SC: {name}"
        pi = stationary_pi(A)
        bs = [0.0, 0.4, 1.5, 3.0] if n > 90 else [0.0, 0.2, 0.4, 1.0, 2.0, 4.0]
        gaps_pi = [phi_sink(D, b, pi) - B_qd(q, d, b) for b in bs]
        gaps_mx = [log_rho_gibbs(D, b) - B_qd(q, d, b) for b in bs]
        min_mx = min(gaps_mx)
        assert min_mx >= -1e-11, f"B6-Max failed on {name}: {min_mx}"
        print(f"    {name:<29} (n={n:>3}, d={d:>2}): min_pi={min(gaps_pi):+.6f} | min_B6Max={min_mx:+.6f} [PASS]")

    # 2C. Aggressive Deterministic SA Kill-Hunt for B6-Max (q=2, 3, 4) & B6 (q=2, 3)
    rng = np.random.default_rng(20261225)
    sa_tot = 0
    for n, d, q in [(8, 3, 2), (10, 4, 2), (11, 3, 3), (14, 4, 3), (14, 3, 4), (18, 4, 4)]:
        A = circulant(n, range(1, d + 1))
        b_grid = [0.0, 0.3, 0.8, 2.0, 4.0]
        cur = min(log_rho_gibbs(shortest_path_matrix(A), b) - B_qd(q, d, b) for b in b_grid)
        best_mx = cur
        best_pi = 1e9
        valid = 0
        for _ in range(220):
            A_try = A.copy()
            u = int(rng.integers(0, n))
            outs = np.flatnonzero(A_try[u])
            if rng.random() < 0.75 or len(outs) <= d:
                v_old = int(outs[rng.integers(0, len(outs))])
                cands = [w for w in range(n) if w != u and A_try[u, w] == 0 and A_try[w, u] == 0]
                if not cands:
                    continue
                A_try[u, v_old] = 0
                A_try[u, int(cands[rng.integers(0, len(cands))])] = 1
            else:
                A_try[u, int(outs[rng.integers(0, len(outs))])] = 0
            if not is_qfree(A_try, q):
                continue
            Dm = shortest_path_matrix(A_try)
            if np.any(Dm < 0):
                continue
            dm = int(np.min(A_try.sum(axis=1)))
            val_mx = min(log_rho_gibbs(Dm, b) - B_qd(q, dm, b) for b in b_grid)
            assert val_mx >= -1e-11
            valid += 1
            sa_tot += 1
            if q <= 3:
                pm = stationary_pi(A_try)
                val_pi = min(phi_sink(Dm, b, pm) - B_qd(q, dm, b) for b in (0.0, 0.5, 2.0))
                assert val_pi >= -1e-10
                if val_pi < best_pi:
                    best_pi = val_pi
            if val_mx < cur or rng.random() < math.exp((cur - val_mx) / 0.004):
                A = A_try
                cur = val_mx
                if val_mx < best_mx:
                    best_mx = val_mx
        pi_str = f", min_pi={best_pi:+.6f}" if q <= 3 else ""
        print(f"  [PASS] SA q={q}, n={n:>2}, d={d}: {valid:>3} valid irregular moves, min_B6Max={best_mx:+.6f}{pi_str} (0 viols).")
    assert sa_tot > 250


# =============================================================================
# Section 3: Non-Abelian Cayley All-q, All-beta Closure (Theorem 2A)
# =============================================================================

def verify_section3_nonabelian_cayley():
    print("\n" + "=" * 96)
    print("SECTION 3: NON-ABELIAN CAYLEY ALL-q, ALL-beta CLOSURE VIA HAMIDOUNE ATOMS (THEOREM 2A)")
    print("=" * 96)

    groups = [
        ("A_4", group_sym(4, alt=True)),
        ("Dic_3", group_dicyclic(3)),
        ("D_7", group_semidirect_Zp_Zr(7, 2, 6)),
        ("Dic_4", group_dicyclic(4)),
        ("Z_7|xZ_3", group_semidirect_Zp_Zr(7, 3, 2)),
        ("S_4", group_sym(4, alt=False)),
        ("Dic_6", group_dicyclic(6)),
        ("Heis_3", group_heisenberg_Z3()),
        ("Z_13|xZ_3", group_semidirect_Zp_Zr(13, 3, 3)),
        ("Z_11|xZ_5", group_semidirect_Zp_Zr(11, 5, 3)),
        ("A_5", group_sym(5, alt=True)),
    ]
    total_tested = 0
    rng = np.random.default_rng(77)
    for name, mul in groups:
        n = mul.shape[0]
        e_idx = int(np.where(np.all(mul == np.arange(n)[None, :], axis=1))[0][0])
        inv = np.array([int(np.where(mul[i] == e_idx)[0][0]) for i in range(n)], dtype=np.int32)
        non_id = [i for i in range(n) if i != e_idx and i != inv[i]]
        parts = []
        for q in (2, 3, 4):
            d_max = min((n - 1) // q, len(non_id) // 2)
            tested = 0
            min_bg = 10**9
            min_pg = 1e9
            seen = set()
            for d in range(2, d_max + 1):
                for _ in range(35):
                    cand = non_id.copy()
                    rng.shuffle(cand)
                    S = []
                    for x in cand:
                        if len(S) == d:
                            break
                        if inv[x] in S:
                            continue
                        S_try = S + [x]
                        reach = set(S_try)
                        ok = True
                        for _st in range(2, q + 1):
                            nxt = set()
                            for u in reach:
                                for s in S_try:
                                    nxt.add(int(mul[u, s]))
                            if e_idx in nxt:
                                ok = False
                                break
                            reach = nxt
                        if ok:
                            S.append(x)
                    if len(S) < d:
                        continue
                    key = tuple(sorted(S))
                    if key in seen:
                        continue
                    seen.add(key)
                    dist = np.full(n, -1, dtype=np.int32)
                    dist[e_idx] = 0
                    dq = deque([e_idx])
                    while dq:
                        u = dq.popleft()
                        du = dist[u] + 1
                        for s in S:
                            v = int(mul[u, s])
                            if dist[v] == -1:
                                dist[v] = du
                                dq.append(v)
                    if np.any(dist < 0):
                        continue
                    tested += 1
                    total_tested += 1
                    for m in range(1, q + 1):
                        bg = int(np.sum(dist <= m)) - (m * d + 1)
                        assert bg >= 0
                        if bg < min_bg:
                            min_bg = bg
                    for b in (0.0, 0.3, 1.0, 3.0):
                        pg = math.log(float(np.sum(np.exp(-b * dist)))) - B_qd(q, d, b)
                        assert pg >= -1e-12
                        if pg < min_pg:
                            min_pg = pg
            parts.append(f"q={q}:{tested}(minBm={min_bg:+d},minPhi={min_pg:+.4f})" if tested else f"q={q}:0")
        print(f"  [PASS] {name:<10} (n={n:>2}): " + " | ".join(parts))

    # Explicit Case-2 Verification (NON-NORMAL proper subgroup atom H = Z_5 <= Z_11 |x Z_5 with kappa < d!)
    elems55 = [(a, b) for b in range(5) for a in range(11)]

    def mul55(e1, e2):
        return ((e1[0] + pow(3, e1[1], 11) * e2[0]) % 11, (e1[1] + e2[1]) % 5)

    def inv55(e):
        return next(f for f in elems55 if mul55(e, f) == (0, 0))

    H5 = [(0, b) for b in range(5)]
    assert not all(mul55(mul55(g, h), inv55(g)) in H5 for g in elems55 for h in H5)
    Hs5 = [mul55(h, (1, 0)) for h in H5]
    S_H5 = [(0, 1), (0, 2)]
    S_15 = Hs5[:-1]
    S55 = S_H5 + S_15
    assert all(inv55(x) not in S55 for x in S55)
    A_H5 = {(0, 0)} | set(S_H5)
    AH_S1 = {mul55(a, b) for a in A_H5 for b in S_15}
    assert AH_S1 == set(Hs5)
    A55 = {(0, 0)} | set(S55)
    A55_2 = {mul55(a, b) for a in A55 for b in A55}
    assert len(A55) == 7 and len(A55_2) == 31 >= 2 * 6 + 1
    print(f"  [PASS] Thm 2A Case-2 non-normal H=Z_5 <= Z_11|xZ_5 (|H|=5, d_0=2, |S_1|=4, d=6, kappa=5 < d):")
    print(f"         Pigeonhole fill A_H*S_1 == H*S_1 (5==5), r=11 >= 2*1+1, |B_2^+|={len(A55_2)} >= 13; total tested={total_tested} (0 viols).")


# =============================================================================
# Section 4: Universal delta+ >= 2 Pointwise Ball Growth & Out-Clone Lemma (Thm 2B)
# =============================================================================

def verify_section4_delta2_pointwise():
    print("\n" + "=" * 96)
    print("SECTION 4: OUT-CLONE HOMOMORPHISM LEMMA & ALL delta+ >= 2 B6-MAX CLOSURE (THEOREM 2B)")
    print("=" * 96)

    # 4A. Direct check of the General Out-Clone Homomorphism Lemma on H in QFree(m) with delta+(H) >= 1!
    def build_out_clone_cover(H, d_target):
        n = H.shape[0]
        degs = H.sum(axis=1)
        assert int(np.min(degs)) >= 1
        y_rep = [int(np.flatnonzero(H[u])[0]) for u in range(n)]
        clones = []
        clone_map = [[] for _ in range(n)]
        phi = list(range(n))
        for u in range(n):
            r_u = max(0, d_target - int(degs[u]))
            for _ in range(r_u):
                cid = n + len(clones)
                clones.append((u, y_rep[u]))
                clone_map[u].append(cid)
                phi.append(y_rep[u])
        N_tot = n + len(clones)
        Ht = np.zeros((N_tot, N_tot), dtype=np.int8)
        Ht[:n, :n] = H
        for cid, (u, _) in enumerate(clones, start=n):
            Ht[u, cid] = 1
        # Set O_{Ht}(cid) = O_{Ht}(y_u)
        for cid, (_, y_u) in enumerate(clones, start=n):
            Ht[cid, :] = Ht[y_u, :]
        return Ht, phi

    # Test on C_5 (q=4, d_target=2 and d_target=3) and C_6 + 2 chords (q=4, d_target=2)!
    H_c5 = circulant(5, [1])
    for dt in (2, 3):
        Ht, phi = build_out_clone_cover(H_c5, dt)
        assert Ht.shape[0] == 5 + 5 * (dt - 1)
        assert int(np.min(Ht.sum(axis=1))) >= dt
        assert is_qfree(Ht, 4)
        # Verify exact digraph homomorphism phi: Ht -> H_c5!
        for u in range(Ht.shape[0]):
            for v in np.flatnonzero(Ht[u]):
                assert H_c5[phi[u], phi[int(v)]] == 1
    H_c6 = circulant(6, [1]).copy()
    H_c6[0, 2] = 1
    H_c6[1, 3] = 1
    Ht6, phi6 = build_out_clone_cover(H_c6, 2)
    assert Ht6.shape[0] == 6 + 4 == 10 and int(np.min(Ht6.sum(axis=1))) >= 2 and is_qfree(Ht6, 4)
    for u in range(Ht6.shape[0]):
        for v in np.flatnonzero(Ht6[u]):
            assert H_c6[phi6[u], phi6[int(v)]] == 1
    print("  [PASS] Out-Clone Homomorphism Lemma verified on C_5 (d=2,3) & C_6+2chords (d=2): exact hom + QFree(4) + delta+>=d.")

    # 4B. Pointwise |B_m^+(v)| >= 2 min(m, q) + 1 AND row-sum >= exp(B_{q,2}) AND B6-Max across 2-reg & irregular delta+>=2!
    rng = np.random.default_rng(2026)
    tot_2reg, tot_irreg = 0, 0
    min_unif_2reg = 1e9
    for q, ns in [(2, [6, 7, 8, 9]), (3, [8, 9, 10, 12]), (4, [10, 11, 12, 14]), (5, [12, 14, 16])]:
        # 2-regular MCMC
        for n in ns:
            A = circulant(n, [1, 2])
            for _ in range(120):
                arcs = np.argwhere(A == 1)
                i1, i2 = rng.choice(len(arcs), size=2, replace=False)
                u1, v1 = int(arcs[i1, 0]), int(arcs[i1, 1])
                u2, v2 = int(arcs[i2, 0]), int(arcs[i2, 1])
                if u1 == u2 or v1 == v2 or u1 == v2 or u2 == v1 or A[u1, v2] or A[u2, v1]:
                    continue
                A[u1, v1] = 0
                A[u2, v2] = 0
                A[u1, v2] = 1
                A[u2, v1] = 1
                if not is_qfree(A, q):
                    A[u1, v2] = 0
                    A[u2, v1] = 0
                    A[u1, v1] = 1
                    A[u2, v2] = 1
                    continue
                D = shortest_path_matrix(A)
                if np.any(D < 0):
                    A[u1, v2] = 0
                    A[u2, v1] = 0
                    A[u1, v1] = 1
                    A[u2, v2] = 1
                    continue
                tot_2reg += 1
                for m in range(1, q + 1):
                    assert int(np.min(np.sum(D <= m, axis=1))) >= 2 * m + 1
                for b in (0.3, 1.0, 3.0):
                    rsums = np.sum(np.exp(-b * D.astype(float)), axis=1)
                    assert float(np.min(rsums)) >= math.exp(B_qd(q, 2, b)) - 1e-12
                    assert log_rho_gibbs(D, b) >= B_qd(q, 2, b) - 1e-12
                if tot_2reg % 5 == 0:
                    g_u = phi_sink(D, 1.0, np.ones(n) / n) - B_qd(q, 2, 1.0)
                    assert g_u >= -1e-11
                    min_unif_2reg = min(min_unif_2reg, g_u)

        # Irregular non-Eulerian delta+ >= 2 MCMC (redirects + arc additions)
        for n in ns:
            A = circulant(n, [1, 2])
            for _ in range(120):
                A_try = A.copy()
                u = int(rng.integers(0, n))
                outs = np.flatnonzero(A_try[u])
                cands = [w for w in range(n) if w != u and A_try[u, w] == 0 and A_try[w, u] == 0]
                if not cands:
                    continue
                if rng.random() < 0.7 or len(outs) >= 3:
                    A_try[u, int(outs[rng.integers(0, len(outs))])] = 0
                A_try[u, int(cands[rng.integers(0, len(cands))])] = 1
                if int(np.min(A_try.sum(axis=1))) < 2 or not is_qfree(A_try, q):
                    continue
                D = shortest_path_matrix(A_try)
                if np.any(D < 0):
                    continue
                A = A_try
                tot_irreg += 1
                for m in range(1, q + 1):
                    assert int(np.min(np.sum(D <= m, axis=1))) >= 2 * m + 1
                for b in (0.4, 1.5):
                    rsums = np.sum(np.exp(-b * D.astype(float)), axis=1)
                    assert float(np.min(rsums)) >= math.exp(B_qd(q, 2, b)) - 1e-12
                    assert log_rho_gibbs(D, b) >= B_qd(q, 2, b) - 1e-12

    # 4C. Sharp obstruction: row/col sums >= M does NOT imply unweighted Phi_Sink(K, Unif) >= log M!
    # Source block {0,3} -> middle vertex {4} -> sink block {1,2}: forces S_44 -> 1 and Phi_Sink -> (4/5) log 2 < log 2!
    B5 = np.array([
        [1, 1, 0, 1, 1],
        [0, 1, 1, 0, 0],
        [0, 1, 1, 0, 0],
        [1, 1, 0, 1, 1],
        [0, 0, 1, 0, 1],
    ], dtype=float)
    K5 = np.where(B5 > 0, 1.0, 1e-4)
    u5, v5 = np.ones(5), np.ones(5)
    for _ in range(3000):
        u5 = 1.0 / (K5 @ v5)
        v5 = 1.0 / (K5.T @ u5)
    phi_k5 = -float(np.mean(np.log(u5 * v5)))
    M5 = min(float(K5.sum(axis=1).min()), float(K5.sum(axis=0).min()))
    gap_k5 = phi_k5 - math.log(M5)
    assert M5 >= 2.0 and gap_k5 < -0.10
    print(f"  [PASS] Thm 2B pointwise |B_m^+|>=2m+1 & B6-Max verified on {tot_2reg} 2-reg + {tot_irreg} irreg delta+>=2 QFree(2..5) graphs (0 viols).")
    print(f"         Sampled unweighted 2-reg min(Phi_Unif(1.0)-B) = {min_unif_2reg:+.6f} >= 0.")
    print(f"  [OBSTR] General matrix row/col sum >= M =/=> Phi_Sink(K, Unif) >= log M: exact 5x5 witness gap = {gap_k5:+.6f} < 0.")


# =============================================================================
# Section 5: Non-Stationary / k-Periodic & Reversed-Branching Variational Mixing (Thms 3A-3C)
# =============================================================================

def verify_section5_nonstationary_variational():
    print("\n" + "=" * 96)
    print("SECTION 5: NON-STATIONARY / k-PERIODIC & REVERSED-BRANCHING VARIATIONAL KERNELS (THMS 3A-3C)")
    print("=" * 96)

    def eval_var(Q, pi, D, beta):
        H_rows = -np.sum(np.where(Q > 0, Q * np.log(np.maximum(Q, 1e-300)), 0.0), axis=1)
        return float(np.sum(pi * (H_rows - beta * np.sum(Q * D, axis=1))))

    def ambig(Ks, cs, pi):
        Qm = sum(cs[m] * Ks[m] for m in range(len(cs)))
        H_c = -sum(c * math.log(c) for c in cs)
        H_ms = [
            float(np.sum(pi * (-np.sum(np.where(Km > 0, Km * np.log(np.maximum(Km, 1e-300)), 0.0), axis=1))))
            for Km in Ks
        ]
        H_Q = float(np.sum(pi * (-np.sum(np.where(Qm > 0, Qm * np.log(np.maximum(Qm, 1e-300)), 0.0), axis=1))))
        return H_c + sum(cs[m] * H_ms[m] for m in range(len(cs))) - H_Q

    # Build Dic_3 QFree(3) (12v, 3-regular non-Abelian Cayley!)
    elems_d3 = [(i, j) for j in range(2) for i in range(6)]
    idx_d3 = {e: k for k, e in enumerate(elems_d3)}

    def mul_d3(e1, e2):
        i1, j1 = e1
        i2, j2 = e2
        if j1 == 0:
            return ((i1 + i2) % 6, j2)
        return ((i1 - i2 + (3 if j2 else 0)) % 6, 1 - j2)

    A_dic3 = np.zeros((12, 12), dtype=np.int8)
    for i, e in enumerate(elems_d3):
        for s in [(1, 0), (0, 1), (1, 1)]:
            A_dic3[i, idx_d3[mul_d3(e, s)]] = 1
    assert is_qfree(A_dic3, 3)

    # 5A. Regular k-periodic Hall-permutation transport K^(m) = P * sigma_2 * ... * sigma_m
    reg_tests = [
        ("C5^{1,2} (q=2, d=2)", circulant(5, [1, 2]), 2, True),
        ("C7^{1,2} (q=3, d=2)", circulant(7, [1, 2]), 3, True),
        ("C9^{1,2} (q=4, d=2)", circulant(9, [1, 2]), 4, True),
        ("C10^{1,2,3} (q=3, d=3)", circulant(10, [1, 2, 3]), 3, True),
        ("C7^{1,2}[I_2] (q=3, d=4)", blowup_unweighted(circulant(7, [1, 2]), [2] * 7), 3, True),
        ("Dic_3 (non-Abelian, q=3)", A_dic3, 3, True),
        ("C15^{1,2,4,8} (q=3, d=4)", circulant(15, [1, 2, 4, 8]), 3, False),
        ("W_4^(3) (q=3, d=4)", build_Wd_L(4, 3), 3, False),
        ("T11_obs (q=2, d=5)", build_T11_obs(), 2, False),
    ]
    for name, A, q, expect_zero_amb in reg_tests:
        n = A.shape[0]
        d = int(A.sum(axis=1)[0])
        D = shortest_path_matrix(A)
        pi = np.ones(n) / n
        P = A.astype(float) / d
        K_stat = [np.eye(n)]
        for _ in range(q):
            K_stat.append(K_stat[-1] @ P)
        K_in = [np.eye(n), P.copy()]
        cum = np.eye(n) + (P > 0).astype(float)
        for _ in range(2, q + 1):
            prev = K_in[-1]
            cost = np.where(A > 0, prev.T @ cum, 1e6)
            ri, ci = linear_sum_assignment(cost)
            sig = np.zeros((n, n))
            sig[ri, ci] = 1.0
            assert np.all(sig <= A)
            Km = prev @ sig
            K_in.append(Km)
            cum = cum + (Km > 0).astype(float)
        b = 1.0
        Z = 1.0 + d * sum(math.exp(-m * b) for m in range(1, q + 1))
        cs = [1.0 / Z] + [d * math.exp(-m * b) / Z for m in range(1, q + 1)]
        Q_st = sum(cs[m] * K_stat[m] for m in range(q + 1))
        Q_in = sum(cs[m] * K_in[m] for m in range(q + 1))
        h_st = ambig(K_stat, cs, pi)
        h_in = ambig(K_in, cs, pi)
        v_st = eval_var(Q_st, pi, D, b)
        v_in = eval_var(Q_in, pi, D, b)
        Bv = B_qd(q, d, b)
        if expect_zero_amb:
            assert abs(h_in) < 1e-12 and v_in >= Bv - 1e-12
            if not name.startswith("Dic_3"):
                assert h_st > 0.09 and v_st < Bv - 1e-3  # shift-stationary FAILS while k-periodic PASSES!
        else:
            assert h_in > 1e-3  # confirms exact permutation-transport obstruction!
        print(f"  [{'ZERO-AMB PASS' if expect_zero_amb else 'PERM-OBSTRUCT'}] {name:<24}: "
              f"stat(H_T={h_st:.4f}, val-B={v_st-Bv:+.5f}) -> k-per(H_T={h_in:.4f}, val-B={v_in-Bv:+.5f})")

    # 5B. Verify exact equivalence on regular QFree(2): A*sigma disjoint from A <=> sigma <= A \ supp(A^T A)!
    A_t11 = build_T11_obs()
    clean_t11 = (A_t11 > 0) & ((A_t11.T @ A_t11) == 0)
    assert int(np.sum(clean_t11)) < 11  # Not even 11 clean arcs, so NO 1-factor exists!
    print(f"  [PASS] Exact TT-base characterization on W40 T11_obs: |A \\ supp(A^T A)| = {int(np.sum(clean_t11))} < 11 => no 2-perm transport.")

    # 5C. Theorem 3C: Reversed-Branching Clean-Circulation Closure on IRREGULAR non-Eulerian QFree(2) WITH TTs!
    # 15v irregular non-Eulerian digraph on Z_5 x {0, 1, 2}:
    #   intra-block: (a, 0) -> (a, 1)
    #   cross-block: (a, 0) -> (a+1, {0,1,2}) [d+=4], (a, 1) & (a, 2) -> (a+1, {0,2}) [d+=2]
    # Irregular (d+ in {2, 4}, d- in {2, 3}), non-Eulerian, 15 transitive triangles, QFree(4) (hence QFree(2))!
    A_ir = np.zeros((15, 15), dtype=np.int8)
    for a in range(5):
        b = (a + 1) % 5
        A_ir[3 * a, 3 * a + 1] = 1
        for j in range(3):
            A_ir[3 * a, 3 * b + j] = 1
        A_ir[3 * a + 1, 3 * b + 0] = 1
        A_ir[3 * a + 1, 3 * b + 2] = 1
        A_ir[3 * a + 2, 3 * b + 0] = 1
        A_ir[3 * a + 2, 3 * b + 2] = 1
    assert is_qfree(A_ir, 2) and is_qfree(A_ir, 4)
    n_ir = A_ir.shape[0]
    tt_cnt = int(np.sum((A_ir.astype(int) @ A_ir.astype(int)) * A_ir))
    assert tt_cnt == 15 and not np.array_equal(A_ir.sum(axis=1), A_ir.sum(axis=0))
    D_ir = shortest_path_matrix(A_ir)
    pi_ir = stationary_pi(A_ir)
    P_ir = A_ir.astype(float) / A_ir.sum(axis=1, keepdims=True)
    d_geom_ir = math.exp(float(np.sum(pi_ir * np.log(A_ir.sum(axis=1)))))
    # Clean-head subgraph A_clean^head = {(u, v) in A : (A A^T)_{u, v} == 0}
    A_ch = (A_ir > 0) & ((A_ir.astype(int) @ A_ir.T.astype(int)) == 0)
    edges_ch = np.argwhere(A_ch)
    m_ch = len(edges_ch)
    A_eq = np.zeros((2 * n_ir, m_ch))
    for k_i, (u, v) in enumerate(edges_ch):
        A_eq[u, k_i] = 1.0
        A_eq[n_ir + v, k_i] = 1.0
    res_ch = linprog(np.zeros(m_ch), A_eq=A_eq, b_eq=np.concatenate([pi_ir, pi_ir]), bounds=(0.0, None), method="highs")
    assert res_ch.success
    F_ch = np.zeros((n_ir, n_ir))
    for k_i, (u, v) in enumerate(edges_ch):
        F_ch[u, v] = res_ch.x[k_i]
    P_clean = F_ch / pi_ir[:, None]
    assert float(np.max(np.abs(P_clean.sum(axis=1) - 1.0))) < 1e-11
    assert float(np.max(np.abs(pi_ir @ P_clean - pi_ir))) < 1e-11
    # Reversed-branching q=2 kernels K^(0) = I, K^(1) = P, K^(2) = P_clean @ P!
    K_rb = [np.eye(n_ir), P_ir, P_clean @ P_ir]
    K_st_ir = [np.eye(n_ir), P_ir, P_ir @ P_ir]
    # Verify ALL 3 supports of K_rb are 100% pairwise disjoint AND H(K_rb[2] | X_0) >= log(d_geom)!!
    for i1 in range(3):
        for i2 in range(i1 + 1, 3):
            assert float(np.max(np.minimum(K_rb[i1], K_rb[i2]))) < 1e-12
    h_st_1 = None
    for b in (0.0, 0.5, 1.0, 2.5):
        Z_ir = 1.0 + d_geom_ir * (math.exp(-b) + math.exp(-2.0 * b))
        cs_ir = [1.0 / Z_ir, d_geom_ir * math.exp(-b) / Z_ir, d_geom_ir * math.exp(-2.0 * b) / Z_ir]
        h_st_ir = ambig(K_st_ir, cs_ir, pi_ir)
        h_rb_ir = ambig(K_rb, cs_ir, pi_ir)
        if b == 1.0:
            h_st_1 = h_st_ir
        Q_rb = sum(cs_ir[m] * K_rb[m] for m in range(3))
        v_rb = eval_var(Q_rb, pi_ir, D_ir, b)
        assert abs(h_rb_ir) < 1e-11 and h_st_ir > 1e-4
        assert v_rb >= math.log(Z_ir) - 1e-11  # Beats FULL B_{2, d_geom(pi)}(beta)!!
        assert phi_sink(D_ir, b, pi_ir) >= v_rb - 1e-11
    assert h_st_1 is not None and h_st_1 > 0.01
    print(f"  [PASS] Thm 3C Reversed-Branching on irregular non-Eulerian 15v ({tt_cnt} TTs, d+ in {{2,4}}, d_geom={d_geom_ir:.4f}):")
    print(f"         Shift-stat H_T(b=1)={h_st_1:.4f} -> Rev-Branch H_T=0.000000, "
          f"var_LB >= B_{{2, d_geom}} for all beta!")


def main():
    t0 = time.time()
    verify_section1_disproof_and_nogo()
    verify_section2_gibbs_perron_and_walls()
    verify_section3_nonabelian_cayley()
    verify_section4_delta2_pointwise()
    verify_section5_nonstationary_variational()
    print("\n" + "=" * 96)
    print(f"ALL WAVE 12 SLOT 1A VERIFICATION CHECKS PASSED (EXIT=0, 0 WARNINGS) in {time.time() - t0:.2f}s")
    print("=" * 96)


if __name__ == "__main__":
    main()
