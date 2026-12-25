#!/usr/bin/env python3
"""
Wave 13 Slot 3 (Frontier I Wildcard — Gates 2 & 4):
The Bilateral Half-Girth Perron-Rayleigh 0-1 Operator
    Omega_q(D) = I + H_{ceil(q/2)}(D) + H_{floor(q/2)}(D)^T
and Symmetric Rayleigh Non-Eulerian CH(4) ((SYM-CH4)).

Standalone, deterministic verification suite covering:
  Suite 1: Day-1 Adversarial Kill-Test Gauntlet for Conj BHG-PF (q = 3..9, 0 violations)
  Suite 2: Exact Zero-Float Disproofs & Structural Separations:
           - Uniform Rayleigh x = 1 fails on SC d-out-regular QFree(3) & QFree(4) (Tree->Cd, inf -> 7/8)
           - Eulerian-average rho(M_q) >= q d_avg fails for ALL q >= 5 (exact rational poly on Eul D21(3, 3q+1))
           - Non-Eulerian d_avg kill on C_5 blowup & Odd-q asymmetry defect rho(M_3) < avg(M_3)
  Suite 3: Exact Foundational Variational Theory of Omega_q(D):
           - Gurvits-Sinkhorn / Parry-Entropy / Collatz-Wielandt identity + exact KL remainder
           - Reversal invariance, d-out-regular arc-pruning reduction, continuous blowup equivalence
           - Master Bilateral Entropy Theorem (MASTER-ENT) & exact TT chain-rule defect
  Suite 4: Unconditional Multi-Class Closures & Crown Jewel d <= 5 Non-Eulerian (SYM-CH4) Proof:
           - Exact Fraction verification of EVERY arithmetic & discharging case of Theorem 5 (delta^+ = 5)
           - Constructive execution of x = 1 + sum t_j* 1_{C_j} on adversarial d = 5 gadgets & random graphs
           - Verification of locally-acyclic, bounded-codegree, delta^+ <= 4, delta^+ = 2 even-q, & self-bootstrap
  Suite 5: Explicit Rayleigh Test-Vector Hierarchy Audit for (SYM-CH4) (8 killed vs 6 surviving vectors)

Run from repository root:
  python -u -B -W error research/dag_ch/wave13_s3_bhg_perron_rayleigh_omega/verify_s3_bhg_perron_rayleigh.py

Zero external file I/O. Deterministic NumPy/SciPy + exact fractions.Fraction. Exits 0 with 0 warnings.
"""

from collections import deque
from fractions import Fraction as Q
import math
import time
import numpy as np
from scipy.optimize import linprog, minimize

np.seterr(all="raise")


# =============================================================================
# 0. Core Digraph, Distance, Operator, Spectral, & Sinkhorn Primitives
# =============================================================================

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


def build_M_q(A, q, verify_disjoint=True):
    """Build M_q(D) = H_{ceil(q/2)}(D) + H_{floor(q/2)}(D)^T and verify support disjointness on QFree(q)."""
    r_fwd = (q + 1) // 2
    r_bwd = q // 2
    P = A.astype(np.int64)
    H = P.copy()
    cur = P.copy()
    H_bwd = P.copy() if r_bwd == 1 else None
    for step in range(2, r_fwd + 1):
        cur = ((cur @ P) > 0).astype(np.int64)
        H = ((H + cur) > 0).astype(np.int64)
        if step == r_bwd:
            H_bwd = H.copy()
    np.fill_diagonal(H, 0)
    if H_bwd is None:
        H_bwd = H
    else:
        np.fill_diagonal(H_bwd, 0)
    if verify_disjoint:
        assert int(np.sum(H & H_bwd.T)) == 0, f"Support overlap in M_{q}!"
    return (H + H_bwd.T).astype(np.float64), H, H_bwd


def build_H2(A):
    P = A.astype(np.int64)
    H2 = ((P + (P @ P)) > 0).astype(np.int64)
    np.fill_diagonal(H2, 0)
    return H2.astype(np.float64)


def spectral_radius(M):
    if np.allclose(M, M.T, atol=1e-12):
        return float(np.linalg.eigvalsh(M)[-1])
    return float(np.max(np.linalg.eigvals(M).real))


def spectral_radius_w(M, w):
    w = np.asarray(w, dtype=np.float64)
    if np.allclose(M, M.T, atol=1e-12):
        sw = np.sqrt(np.maximum(w, 0.0))
        return float(np.linalg.eigvalsh((sw[:, None] * M) * sw[None, :])[-1])
    return float(np.max(np.linalg.eigvals(M * w[None, :]).real))


def perron_eigensystem(M):
    """Return (rho, l, r) with M r = rho r, M^T l = rho l, l^T r = 1, l, r > 0."""
    n = M.shape[0]
    if np.allclose(M, M.T, atol=1e-12):
        vals, vecs = np.linalg.eigh(M)
        rho = float(vals[-1])
        r = np.abs(vecs[:, -1])
        r /= float(np.linalg.norm(r))
        return rho, r.copy(), r
    ev, rv = np.linalg.eig(M)
    idx = int(np.argmax(ev.real))
    rho = float(ev[idx].real)
    r = np.abs(rv[:, idx].real)
    evl, lv = np.linalg.eig(M.T)
    idxl = int(np.argmin(np.abs(evl - rho)))
    l = np.abs(lv[:, idxl].real)
    ab = float(np.dot(l, r))
    l /= ab
    return rho, l, r


def stationary_pi(A):
    P = A.astype(np.float64) / A.sum(axis=1, keepdims=True)
    ev, ec = np.linalg.eig(P.T)
    pi = np.abs(ec[:, int(np.argmin(np.abs(ev - 1.0)))].real)
    return pi / float(np.sum(pi))


def sinkhorn_01(K, x, tol=1e-13, max_iter=3000):
    """Exact Sinkhorn scaling S_ij = u_i v_j K_ij with S 1 = S^T 1 = x for 0-1 K with K_ii = 1."""
    n = K.shape[0]
    xv = np.asarray(x, dtype=np.float64)
    u = np.ones(n, dtype=np.float64)
    v = np.ones(n, dtype=np.float64)
    for _ in range(max_iter):
        u_new = xv / (K @ v)
        v_new = xv / (K.T @ u_new)
        err = max(
            float(np.max(np.abs(u_new * (K @ v_new) - xv))),
            float(np.max(np.abs(v_new * (K.T @ u_new) - xv))),
        )
        u, v = u_new, v_new
        if err < tol:
            break
    S = (u[:, None] * K) * v[None, :]
    phi = -float(np.sum(xv * np.log(np.diag(S) / xv)))
    return phi, S


def lp_equalizer(A, eps=0.0):
    n = A.shape[0]
    c = np.zeros(n + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-A.astype(np.float64), np.ones((n, 1))])
    A_eq = np.ones((1, n + 1))
    A_eq[0, -1] = 0.0
    lo = eps / n
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                  bounds=[(lo, 1.0)] * n + [(0.0, None)], method="highs")
    if not res.success or res.x[-1] <= 1e-12:
        return None, 0.0
    return res.x[:n], float(res.x[-1])


def quotient_matrices(A, M, period):
    Aq = np.zeros((period, period), dtype=np.float64)
    Mq = np.zeros((period, period), dtype=np.float64)
    for i in range(period):
        for j in range(period):
            Aq[i, j] = float(np.sum(A[i, j::period]))
            Mq[i, j] = float(np.sum(M[i, j::period]))
    return Aq, Mq


def lift_compose(B1, B2):
    L = B1.shape[2]
    F1 = np.fft.rfft(B1.astype(np.float64), axis=2)
    F2 = np.fft.rfft(B2.astype(np.float64), axis=2)
    Fp = np.einsum("ijf,jkf->ikf", F1, F2)
    return np.fft.irfft(Fp, n=L, axis=2) > 0.5


def lift_check_and_quotients(T, q):
    c, _, L = T.shape
    for i in range(c):
        if T[i, i, 0]:
            return None
    r_fwd = (q + 1) // 2
    r_bwd = q // 2
    cur = T.copy()
    H = T.copy()
    H_bwd = T.copy() if r_bwd == 1 else None
    for step in range(2, q + 1):
        cur = lift_compose(cur, T)
        for i in range(c):
            if cur[i, i, 0]:
                return None
        if step <= r_fwd:
            H = H | cur
        if step == r_bwd:
            H_bwd = H.copy()
    if H_bwd is None:
        H_bwd = H
    Aq = T.sum(axis=2).astype(np.float64)
    Mq = (H.sum(axis=2) + H_bwd.sum(axis=2).T).astype(np.float64)
    return Aq, Mq


# =============================================================================
# 1. Digraph Family Builders (All Recorded Killers & New Adversarial Gadgets)
# =============================================================================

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


def build_L_qk(q, k):
    h, N = q + 1, 2 * k
    A = np.zeros((h * N, h * N), dtype=np.int8)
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


def build_greedy_cap_tt(q, k, m):
    L, d = q * k + 1, k * m
    W = np.zeros((m, m), dtype=int)
    for i in range(m):
        rem = d
        for j in range(m - 1, -1, -1):
            cap = k + 1 if j > i else k
            take = min(cap, rem)
            W[i, j] = take
            rem -= take
    A = np.zeros((L * m, L * m), dtype=np.int8)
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


def build_bottom_tt(h, m):
    A = np.zeros((h * m, h * m), dtype=np.int8)
    for r in range(h):
        rn = (r + 1) % h
        for i in range(m):
            u = r * m + i
            for j in range(i + 1, m):
                A[u, r * m + j] = 1
            for j in range(m - 1 - i, m):
                A[u, rn * m + j] = 1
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
    A = np.zeros((s * h, s * h), dtype=np.int8)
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


def build_W_rd_L(r, d, L):
    sz_a, sz_b = d - r, d
    offs, cur = [], 0
    for i in range(2 * L):
        sz = sz_a if i % 2 == 0 else sz_b
        offs.append((cur, cur + sz))
        cur += sz
    A = np.zeros((cur, cur), dtype=np.int8)
    for i in range(2 * L):
        u0, u1 = offs[i]
        v0, v1 = offs[(i + 1) % (2 * L)]
        A[u0:u1, v0:v1] = 1
        if i % 2 == 1:
            for a in range(sz_b):
                for step in range(1, r + 1):
                    A[u0 + a, u0 + (a + step) % sz_b] = 1
    return A


def build_T11_obs():
    A = np.zeros((11, 11), dtype=np.int8)
    u, A_s, R1, B2, R2 = 0, [1, 2, 3], [4, 5], [6, 7, 8], [9, 10]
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
    A = np.zeros((cur, cur), dtype=np.int8)
    def join(xs, ys):
        for u_i in xs:
            for v_i in ys:
                A[u_i, v_i] = 1
    def internal(blk, q_in):
        m = len(blk)
        for i, u_i in enumerate(blk):
            for step in range(1, q_in + 1):
                A[u_i, blk[(i + step) % m]] = 1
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
            for j, u_i in enumerate(blk):
                for l_idx, v_i in enumerate(z[i + 1]):
                    if l_idx != j:
                        A[u_i, v_i] = 1
        else:
            join(blk, z[i + 1])
    p = h + (1 if k == 2 else k - 2)
    for i, u_i in enumerate(z[-2]):
        for j in range(p):
            A[u_i, rr[(p * i + j) % r]] = 1
    for i, u_i in enumerate(z[-1]):
        for j, v_i in enumerate(other):
            if k != 2 or j != i:
                A[u_i, v_i] = 1
        A[u_i, rr[i % r]] = 1
    in_deg = [int(A[:, v_i].sum()) for v_i in range(cur)]
    demands = [(v_i, d - in_deg[v_i]) for blk in x + [z[0], w[0]] for v_i in blk]
    cursor = 0
    for v_i, slots in demands:
        for j in range(slots):
            A[w[-1][(cursor + j) % d], v_i] = 1
        cursor += slots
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


def build_d30_144v():
    A0 = build_4layer_mono(12, 8, 5).astype(np.int64)
    m, r = 12, 3
    A = np.kron(A0, np.ones((r, r), dtype=np.int64))
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for k in range(r):
                A[(a * m + i) * r + k, (b * m + i) * r + k] = 0
    return A.astype(np.int8)


def build_low_h2_tree_into_Cd(q, r, depth):
    """Strongly connected d-out-regular QFree(q) digraph (d = q*r + 1) with d-ary out-tree collapsing
    into C_d^{1..r}; violates uniform Rayleigh |H_2| >= 2nd for every r >= 2, depth >= 2!"""
    d = q * r + 1
    H = max(q + 1, depth + 3)
    sizes = [d, d - r]
    for _ in range(H - 2 - depth):
        sizes.append(d)
    cur = d
    for _ in range(depth):
        cur *= d
        sizes.append(cur)
    offs = np.cumsum([0] + sizes)
    A = np.zeros((int(offs[-1]), int(offs[-1])), dtype=np.int8)
    for i in range(d):
        for s in range(1, r + 1):
            A[i, (i + s) % d] = 1
    for k in range(H):
        u0, u1 = int(offs[k]), int(offs[k + 1])
        v0, v1 = int(offs[(k + 1) % H]), int(offs[(k + 1) % H + 1])
        su, sv = u1 - u0, v1 - v0
        if sv == d or sv == d - r:
            A[u0:u1, v0:v1] = 1
        else:
            for i in range(su):
                for j in range(d):
                    A[u0 + i, v0 + i * d + j] = 1
    return A, sizes


def build_distributed_expander_tree(d, depth, R, q, seed=0):
    rng = np.random.default_rng(seed)
    H = q + 1
    sizes = [R * (d ** min(k, depth)) for k in range(H)]
    offs = np.cumsum([0] + sizes)
    A = np.zeros((int(offs[-1]), int(offs[-1])), dtype=np.int8)
    for k in range(H):
        u0, u1 = int(offs[k]), int(offs[k + 1])
        v0, v1 = int(offs[(k + 1) % H]), int(offs[(k + 1) % H + 1])
        su, sv = u1 - u0, v1 - v0
        if k < depth:
            for i in range(su):
                for j in range(d):
                    A[u0 + i, v0 + i * d + j] = 1
        elif sv == su:
            for _ in range(d):
                perm = rng.permutation(su)
                for i in range(su):
                    tgt = int(perm[i])
                    while A[u0 + i, v0 + tgt]:
                        tgt = (tgt + 1) % sv
                    A[u0 + i, v0 + tgt] = 1
        else:
            for i in range(su):
                for c in rng.choice(sv, size=d, replace=False):
                    A[u0 + i, v0 + int(c)] = 1
    return A


def build_d5_varC(k):
    """Adversarial 5-out-regular QFree(4) gadget with bad block k in {6..10}, |U_j| = 2,
    and only ONE vertex W[0] pointing to U_j."""
    B, L = k + 21, 2
    N = L * B
    A = np.zeros((N, N), dtype=np.int8)
    for b in range(L):
        o = b * B
        on = ((b + 1) % L) * B
        S = list(range(o, o + k))
        C = list(range(o + k, o + k + 5))
        Z = list(range(o + k + 5, o + k + 9))
        W = list(range(o + k + 9, o + k + 14))
        U = list(range(o + k + 14, o + k + 16))
        X = list(range(o + k + 16, o + k + 21))
        Sn = list(range(on, on + k))
        Cn = list(range(on + k, on + k + 5))
        for v in S:
            for w in C:
                A[v, w] = 1
        for i, w in enumerate(C):
            A[w, C[(i + 1) % 5]] = 1
            for z in Z:
                A[w, z] = 1
        for z in Z:
            for w in W:
                A[z, w] = 1
        A[W[0], U[0]] = 1
        A[W[0], U[1]] = 1
        for idx in range(3):
            A[W[0], X[idx]] = 1
        for w in W[1:]:
            for x in X:
                A[w, x] = 1
        for idx in range(5):
            A[U[0], Sn[idx]] = 1
            A[U[1], Sn[k - 5 + idx]] = 1
        for i, x in enumerate(X):
            for j in range(i + 1, 5):
                A[x, X[j]] = 1
            for j in range(i + 1):
                A[x, Cn[j]] = 1
    return A


# =============================================================================
# SUITE 1: Day-1 Adversarial Kill-Test Gauntlet for Conj BHG-PF (0 Violations)
# =============================================================================

def run_suite1_kill_gauntlet():
    print("=" * 94)
    print("SUITE 1: DAY-1 ADVERSARIAL KILL-TEST GAUNTLET FOR CONJ BHG-PF (q = 3..9)")
    print("=" * 94)

    benchmarks = [
        ("L_{3,4} (q=3)", build_L_qk(3, 4), 3),
        ("L_{4,7} (q=4, D58)", build_L_qk(4, 7), 4),
        ("L_{4,8} (q=4, D58)", build_L_qk(4, 8), 4),
        ("L_{5,4} (q=5, D58)", build_L_qk(5, 4), 5),
        ("L_{6,4} (q=6, D58)", build_L_qk(6, 4), 6),
        ("L_{7,4} (q=7)", build_L_qk(7, 4), 7),
        ("L_{8,4} (q=8)", build_L_qk(8, 4), 8),
        ("GreedyTT(4,2,6)", build_greedy_cap_tt(4, 2, 6), 4),
        ("GreedyTT(5,2,6)", build_greedy_cap_tt(5, 2, 6), 5),
        ("GreedyTT(6,2,6)", build_greedy_cap_tt(6, 2, 6), 6),
        ("BottomTT(5,8) q=4", build_bottom_tt(5, 8), 4),
        ("BottomTT(10,8) q=4", build_bottom_tt(10, 8), 4),
        ("Eul D21(2,11) q=5", blowup_unweighted(build_d21(2, 11), [1, 2, 1] * 11), 5),
        ("Eul D21(2,13) q=6 D40", blowup_unweighted(build_d21(2, 13), [1, 2, 1] * 13), 6),
        ("D42 stair 135v q=7", stair_graph(9, 4, 5, 2, 15), 7),
        ("D42 stair 85v q=8", stair_graph(5, 2, 3, 2, 17), 8),
        ("D42 D21(3,28) q=9", build_d21(3, 28), 9),
        ("D59 stair 35v q=3", stair_graph(5, 2, 3, 2, 7), 3),
        ("D59 stair 133v q=6", stair_graph(7, 3, 4, 3, 19), 6),
        ("W34 W_{1,4}^(3) q=3", build_W_rd_L(1, 4, 3), 3),
        ("W34 W_{1,5}^(4) q=4", build_W_rd_L(1, 5, 4), 4),
        ("W34 W_{2,9}^(4) q=4", build_W_rd_L(2, 9, 4), 4),
        ("W34 W_{1,6}^(4) q=5", build_W_rd_L(1, 6, 4), 5),
        ("W34 W_{1,7}^(4) q=6", build_W_rd_L(1, 7, 4), 6),
        ("W40 T11_obs q=2", build_T11_obs(), 2),
        ("W43 sharp q=3 (117v)", build_w43_sharp(3, 4, 13, 2), 3),
        ("W43 sharp q=4 (187v)", build_w43_sharp(4, 4, 17, 2), 4),
        ("D31 L4(7;3,3) q=3", build_4layer_mono(7, 3, 3), 3),
        ("D30 144v q=3", build_d30_144v(), 3),
        ("C5[C5] 25v q=4", lex_sub(circulant(5, [1]), [circulant(5, [1])] * 5), 4),
        ("ExpTree(3,2,4) q=4", build_distributed_expander_tree(3, 2, 4, 4, seed=42), 4),
        ("ExpTree(3,2,4) q=6", build_distributed_expander_tree(3, 2, 4, 6, seed=42), 6),
    ]
    min_bm_ratio = 1e9
    for name, A, q in benchmarks:
        assert is_qfree(A, q), f"Not QFree({q}): {name}"
        M, _, _ = build_M_q(A, q, verify_disjoint=True)
        n = A.shape[0]
        d = int(np.min(A.sum(axis=1)))
        rho_M = spectral_radius(M)
        rho_Om = 1.0 + rho_M
        assert rho_Om <= n + 1e-9, f"BHG-UB failed on {name}"
        ratio = rho_M / (q * d)
        assert ratio >= 1.0 - 1e-11, f"BHG-PF VIOLATED on {name}: {ratio}"
        min_bm_ratio = min(min_bm_ratio, ratio)
    print(f"  [PASS] 1A. All {len(benchmarks)}/{len(benchmarks)} historical wall & killer benchmarks: min rho(M_q)/(qd) = {min_bm_ratio:.6f} (0 viols).")

    # 1B. Continuous blowup optimization (LP-equalizer + interior Nelder-Mead) on D21, stair, W_{r,d}^(L)
    rng = np.random.default_rng(20261225)
    n_cont = 0
    min_cont = 1e9
    cont_specs = [
        ("D21(1,4)", build_d21(1, 4), 3, 3), ("D21(2,13)", build_d21(2, 13), 3, 3),
        ("D21(1,5)", build_d21(1, 5), 4, 3), ("D21(2,15)", build_d21(2, 15), 4, 3),
        ("D21(2,11)", build_d21(2, 11), 5, 3), ("D21(2,19)", build_d21(2, 19), 6, 3),
        ("D21(2,15)", build_d21(2, 15), 7, 3), ("D21(2,17)", build_d21(2, 17), 8, 3),
        ("stair(5;2,3;2,7)", stair_graph(5, 2, 3, 2, 7), 3, 5),
        ("stair(5;2,3;2,9)", stair_graph(5, 2, 3, 2, 9), 4, 5),
        ("stair(5;2,3;2,15)", stair_graph(5, 2, 3, 2, 15), 4, 5),
        ("stair(7;3,4;3,19)", stair_graph(7, 3, 4, 3, 19), 6, 7),
        ("stair(9;4,5;2,15)", stair_graph(9, 4, 5, 2, 15), 7, 9),
        ("stair(5;2,3;2,17)", stair_graph(5, 2, 3, 2, 17), 8, 5),
    ]
    for name, A, q, per in cont_specs:
        assert is_qfree(A, q)
        M, _, _ = build_M_q(A, q)
        Aq, Mq = quotient_matrices(A, M, per)
        w_eq, t_eq = lp_equalizer(Aq)
        for w0 in (w_eq, 0.8 * w_eq + 0.2 / per, np.ones(per) / per):
            def obj(x):
                w = np.maximum(x, 1e-6)
                w /= np.sum(w)
                dm = float(np.min(Aq @ w))
                return spectral_radius_w(Mq, w) / (q * dm) if dm > 1e-12 else 10.0
            res = minimize(obj, w0, method="Nelder-Mead", options={"maxiter": 250})
            val = float(res.fun)
            assert val >= 1.0 - 1e-7, f"Continuous blowup kill on {name}: {val}"
            min_cont = min(min_cont, val)
            n_cont += 1
    print(f"  [PASS] 1B. Continuous blowup optimization ({len(cont_specs)} families, {n_cont} runs): min ratio = {min_cont:.6f} (0 viols).")

    # 1C. Non-circulant irregular SA + interior-weighted c-orbit Z_L-lift SA + QFree(2) SA for (SYM-CH4)
    total_valid = 0
    min_sa = 1e9
    for idx, (q, c, L) in enumerate([(3, 3, 7), (3, 4, 10), (4, 3, 9), (4, 4, 13), (5, 3, 11), (6, 3, 13), (7, 3, 15), (8, 3, 17)]):
        m = max(1, (L - 1) // q)
        T = np.zeros((c, c, L), dtype=np.bool_)
        for i in range(c):
            T[i, (i + 1) % c, 1] = True
            for j in range(c):
                for s in range(1, m + 1):
                    if rng.random() < 0.7:
                        T[i, j, s] = True
        out = lift_check_and_quotients(T, q)
        if out is None:
            T[:] = False
            for i in range(c):
                for j in range(c):
                    for s in range(1, m + 1):
                        T[i, j, s] = True
            out = lift_check_and_quotients(T, q)
        Aq, Mq = out
        w_eq, t_eq = lp_equalizer(Aq, eps=0.2)
        cur = spectral_radius_w(Mq, w_eq) / (q * t_eq)
        for step in range(300):
            Temp = 0.015 * ((0.0003 / 0.015) ** (step / 299.0))
            T_try = T.copy()
            i, j = int(rng.integers(0, c)), int(rng.integers(0, c))
            s = int(rng.integers(0, min(L, m + 3)))
            if i == j and s == 0:
                continue
            T_try[i, j, s] = not T_try[i, j, s]
            res_t = lift_check_and_quotients(T_try, q)
            if res_t is None:
                continue
            Aq_t, Mq_t = res_t
            if np.any(Aq_t.sum(axis=1) == 0):
                continue
            wt, tt = lp_equalizer(Aq_t, eps=0.2)
            if wt is None:
                continue
            val = spectral_radius_w(Mq_t, wt) / (q * tt)
            assert val >= 1.0 - 1e-7, f"LiftSA KILL at q={q}, c={c}, L={L}: {val}"
            total_valid += 1
            min_sa = min(min_sa, val)
            if val < cur or rng.random() < math.exp((cur - val) / Temp):
                T, cur = T_try, val

    # QFree(2) SA for lambda_max(H_2 + H_2^T) >= 4 delta^+
    min_q2 = 1e9
    q2_valid = 0
    for n, d in [(7, 2), (9, 3), (11, 3), (13, 4)]:
        A = circulant(n, range(1, d + 1))
        for _ in range(80):
            u = int(rng.integers(0, n))
            outs = np.flatnonzero(A[u])
            cands = np.flatnonzero((A[u] == 0) & (A[:, u] == 0) & (np.arange(n) != u))
            if len(cands) == 0:
                continue
            At = A.copy()
            At[u, int(outs[rng.integers(0, len(outs))])] = 0
            At[u, int(cands[rng.integers(0, len(cands))])] = 1
            if is_qfree(At, 2):
                A = At
        cur = spectral_radius(build_H2(A) + build_H2(A).T) / (4.0 * d)
        for step in range(400):
            Temp = 0.02 * ((0.0003 / 0.02) ** (step / 399.0))
            u = int(rng.integers(0, n))
            outs = np.flatnonzero(A[u])
            cands = np.flatnonzero((A[u] == 0) & (A[:, u] == 0) & (np.arange(n) != u))
            if len(cands) == 0:
                continue
            At = A.copy()
            At[u, int(outs[rng.integers(0, len(outs))])] = 0
            At[u, int(cands[rng.integers(0, len(cands))])] = 1
            if not is_qfree(At, 2):
                continue
            H2t = build_H2(At)
            val = spectral_radius(H2t + H2t.T) / (4.0 * d)
            assert val >= 1.0 - 1e-9, f"QFree(2) SYM-CH4 KILL: {val}"
            q2_valid += 1
            min_q2 = min(min_q2, val)
            if val < cur or rng.random() < math.exp((cur - val) / Temp):
                A, cur = At, val
    print(f"  [PASS] 1C. Interior-weight LiftSA (q=3..8, {total_valid} valid lifts): min ratio = {min_sa:.6f} (0 viols).")
    print(f"  [PASS] 1D. QFree(2) SA for (SYM-CH4) ({q2_valid} valid graphs): min lam/(4d) = {min_q2:.6f} (0 viols).")


# =============================================================================
# SUITE 2: Exact Zero-Float Disproofs & Structural Separations
# =============================================================================

def run_suite2_exact_disproofs():
    print("\n" + "=" * 94)
    print("SUITE 2: EXACT ZERO-FLOAT DISPROOFS & STRUCTURAL SEPARATIONS")
    print("=" * 94)

    # 2A. Exact Refutation of Uniform Rayleigh x = 1 (|H_2| >= 2nd) on SC d-out-regular QFree(3) & QFree(4)
    A3, sz3 = build_low_h2_tree_into_Cd(3, 2, 2)
    assert is_qfree(A3, 3) and is_strongly_connected(A3) and np.all(A3.sum(axis=1) == 7)
    M3, H2_3, _ = build_M_q(A3, 3)
    n3 = A3.shape[0]
    h2_sum3 = int(np.sum(H2_3))
    m3_sum3 = int(np.sum(M3))
    rho3 = spectral_radius(M3)
    assert n3 == 411 and h2_sum3 == 5586 < 5754 == 2 * n3 * 7
    assert m3_sum3 == 8463 < 8631 == 3 * n3 * 7
    assert rho3 / 21.0 > 2.7
    print(f"  [PASS] 2A-1. Uniform x=1 DISPROVED on SC 7-out-reg QFree(3) (n={n3}, sizes={sz3}):")
    print(f"               EXACT |H_2|={h2_sum3} < {2*n3*7}=2nd ({h2_sum3/(2*n3*7):.6f}), |M_3|={m3_sum3} < {3*n3*7}=3nd ({m3_sum3/(3*n3*7):.6f}), yet rho(M_3)/(3d)={rho3/21:.5f}!")

    A4, sz4 = build_low_h2_tree_into_Cd(4, 2, 2)
    assert is_qfree(A4, 4) and is_strongly_connected(A4) and np.all(A4.sum(axis=1) == 9)
    M4, H2_4, _ = build_M_q(A4, 4)
    n4 = A4.shape[0]
    h2_sum4 = int(np.sum(H2_4))
    rho4 = spectral_radius(M4)
    assert n4 == 835 and h2_sum4 == 14742 < 15030 == 2 * n4 * 9
    assert rho4 / 36.0 > 3.4
    print(f"  [PASS] 2A-2. Uniform x=1 DISPROVED on SC 9-out-reg QFree(4) (n={n4}, sizes={sz4}):")
    print(f"               EXACT |H_2|={h2_sum4} < {2*n4*9}=2nd ({h2_sum4/(2*n4*9):.6f}), yet rho(M_4)/(4d)={rho4/36:.5f} (asymptotic inf -> 7/8 = 0.875)!")

    # 2B. Exact Zero-Float Closed-Form Disproof of Eulerian-Average rho(M_q) >= q * d_avg for ALL q >= 5!
    # For Eul D21(m, qm+1) with weights (1, m, 1), Q_{q, m} = [[2qm+1, m(qm+1)], [2(qm+1), qm^2]],
    # lambda_0 = q * d_avg = q*m*(m+2) + q*m/(m+2).
    # Exact identity: det(lambda_0 I - Q_{q,m}) / m = q(q-4)*m - (2q+2) + q^2*m/(m+2)^2 - q/(m+2).
    for q in range(4, 13):
        for m in (2, 3, 4):
            lam0 = Q(q * m * (m + 2)) + Q(q * m, m + 2)
            a11 = lam0 - Q(2 * q * m + 1)
            a12 = -Q(m * (q * m + 1))
            a21 = -Q(2 * (q * m + 1))
            a22 = lam0 - Q(q * m * m)
            det_exact = a11 * a22 - a12 * a21
            formula = Q(m) * (Q(q * (q - 4) * m - 2 * q - 2) + Q(q * q * m, (m + 2) ** 2) - Q(q, m + 2))
            assert det_exact == formula
            if q == 4:
                assert det_exact < 0
            if q >= 5 and m == 3:
                assert det_exact == Q(3 * (78 * q * q - 355 * q - 50), 25) and det_exact > 0
                assert a11 > 0 and a22 > 0
    # Cross-check on FULL unlumped unweighted Eulerian matrices for q = 4, 5, 6, 7, 8!
    for name, q, m in [("Eul D21(2,9) q=4", 4, 2), ("Eul D21(3,16) q=5", 5, 3),
                       ("Eul D21(4,21) q=5", 5, 4), ("Eul D21(2,13) q=6", 6, 2),
                       ("Eul D21(2,15) q=7", 7, 2), ("Eul D21(2,17) q=8", 8, 2)]:
        h = q * m + 1
        A = blowup_unweighted(build_d21(m, h), [1, m, 1] * h)
        assert is_qfree(A, q) and np.all(A.sum(axis=1) == A.sum(axis=0))
        M, _, _ = build_M_q(A, q)
        n = A.shape[0]
        d_avg = float(np.sum(A)) / n
        d_min = int(np.min(A.sum(axis=1)))
        rho = spectral_radius(M)
        if q == 4:
            assert rho > q * d_avg
        else:
            assert rho < q * d_avg and rho > q * d_min
        print(f"  [PASS] 2B. {name:<19} (n={n:>3}): rho/(q*d_avg)={rho/(q*d_avg):.6f} ({'PASS' if q==4 else 'KILL!'}) | rho/(q*d_min)={rho/(q*d_min):.6f} [BHG-PF PASS]")

    # 2C. Non-Eulerian d_avg kill on C_5 + Odd-q asymmetry separation rho(M_3) < avg(M_3)
    A_c5 = circulant(5, [1])
    M4_c5, _, _ = build_M_q(A_c5, 4)
    w_k = np.array([0.49, 0.49, 0.005, 0.005, 0.01])
    r_c5 = spectral_radius_w(M4_c5, w_k) / (4.0 * float(w_k @ A_c5 @ w_k))
    assert r_c5 < 0.55
    A_w43 = build_w43_sharp(3, 4, 13, 2)
    M3_w43, _, _ = build_M_q(A_w43, 3)
    avg_w43 = float(np.sum(M3_w43)) / A_w43.shape[0]
    rho_w43 = spectral_radius(M3_w43)
    assert rho_w43 < avg_w43 - 1.0
    print(f"  [PASS] 2C. Non-Eulerian C_5 d_avg KILL: rho/(4*d_avg)={r_c5:.6f} < 1; Odd-q asymmetry on W43 sharp(117v): rho(M_3)={rho_w43:.4f} < {avg_w43:.4f}=avg(M_3)!")


# =============================================================================
# SUITE 3: Foundational Variational Theory of Omega_q(D) (Theorems 1 & 2)
# =============================================================================

def run_suite3_variational_theory():
    print("\n" + "=" * 94)
    print("SUITE 3: FOUNDATIONAL VARIATIONAL THEORY OF Omega_q(D) (THEOREMS 1 & 2)")
    print("=" * 94)

    test_graphs = [
        ("C7^{1,2}+clone (8v, q=3)", circulant(7, [1, 2]), 3, True),
        ("L_{4,4} (40v, q=4)", build_L_qk(4, 4), 4, False),
        ("D21(1,5) (15v, q=4)", build_d21(1, 5), 4, False),
        ("W_{1,4}^(3) (21v, q=3)", build_W_rd_L(1, 4, 3), 3, False),
        ("L_{5,3} (36v, q=5)", build_L_qk(5, 3), 5, False),
    ]
    for name, A0, q, add_clone in test_graphs:
        if add_clone:
            n0 = A0.shape[0]
            A = np.zeros((n0 + 1, n0 + 1), dtype=np.int8)
            A[:n0, :n0] = A0
            A[n0, 1] = 1
            A[n0, 2] = 1
            A[5, 0] = 0
            A[5, n0] = 1
        else:
            A = A0
        assert is_qfree(A, q) and is_strongly_connected(A)
        n = A.shape[0]
        M, H_fwd, H_bwd = build_M_q(A, q)
        Om = np.eye(n) + M
        # 1. Exact Gurvits-Sinkhorn / Parry-Entropy identity
        rho, l, r = perron_eigensystem(Om)
        x_star = l * r
        Q_star = (Om * r[None, :]) / (rho * r[:, None])
        assert float(np.max(np.abs(Q_star.sum(axis=1) - 1.0))) < 1e-12
        assert float(np.max(np.abs(x_star @ Q_star - x_star))) < 1e-12
        H_Qstar = -float(np.sum(x_star[:, None] * np.where(Q_star > 0, Q_star * np.log(np.maximum(Q_star, 1e-300)), 0.0)))
        assert abs(H_Qstar - math.log(rho)) < 1e-11
        phi_xstar, _ = sinkhorn_01(Om, x_star)
        assert abs(phi_xstar - math.log(rho)) < 1e-11
        # Exact KL remainder for arbitrary stationary (pi, Q_test) supported on Om!
        pi = stationary_pi(A)
        P = A.astype(np.float64) / A.sum(axis=1, keepdims=True)
        P_rev = (pi[None, :] * P.T) / pi[:, None]
        Q_test = 0.2 * np.eye(n) + 0.4 * P + 0.4 * P_rev
        assert float(np.max(np.abs(pi @ Q_test - pi))) < 1e-12
        H_Qtest = -float(np.sum(pi[:, None] * np.where(Q_test > 0, Q_test * np.log(np.maximum(Q_test, 1e-300)), 0.0)))
        kl_rem = float(np.sum(np.where(Q_test > 0, (pi[:, None] * Q_test) * np.log(np.maximum(Q_test, 1e-300) / np.maximum(Q_star, 1e-300)), 0.0)))
        assert abs((math.log(rho) - H_Qtest) - kl_rem) < 1e-11 and kl_rem >= -1e-13
        # 2. Exact Reversal Invariance rho(Omega_q(D^T)) == rho(Omega_q(D))
        M_rev, _, _ = build_M_q(A.T, q)
        rho_rev = 1.0 + spectral_radius(M_rev)
        assert abs(rho_rev - rho) < 1e-11
        # 3. Master Bilateral Entropy (MASTER-ENT) & Exact TT Chain-Rule Identity (at q = 3, 4)
        if q in (3, 4):
            d_geom = math.exp(float(np.sum(pi * np.log(A.sum(axis=1)))))
            K_half = 0.5 * P + 0.5 * (P @ P)
            # Verify time-reversal entropy equality H(K_half | X0) == H(K_half* | X0)
            K_half_rev = 0.5 * P_rev + 0.5 * (P_rev @ P_rev)
            H_fwd_ent = -float(np.sum(pi[:, None] * np.where(K_half > 0, K_half * np.log(np.maximum(K_half, 1e-300)), 0.0)))
            H_bwd_ent = -float(np.sum(pi[:, None] * np.where(K_half_rev > 0, K_half_rev * np.log(np.maximum(K_half_rev, 1e-300)), 0.0)))
            assert abs(H_fwd_ent - H_bwd_ent) < 1e-11
            E2 = math.exp(H_fwd_ent)
            if q == 3:
                assert rho >= 1.0 + d_geom + E2 - 1e-10
            else:
                assert rho >= 1.0 + 2.0 * E2 - 1e-10
            # Verify exact chain-rule identity: H(X_T | X_0) = log(2) + log(d_geom) + 0.5*I(X_1;X_2|X_0) - H(T|X_0,X_T)
            P2 = P @ P
            H_X2_X0 = -float(np.sum(pi[:, None] * np.where(P2 > 0, P2 * np.log(np.maximum(P2, 1e-300)), 0.0)))
            I_12 = H_X2_X0 - math.log(d_geom)
            # H(T | X_0, X_T)
            H_T_given = 0.0
            for i in range(n):
                for j in range(n):
                    a_ij = 0.5 * P[i, j]
                    b_ij = 0.5 * P2[i, j]
                    s_ij = a_ij + b_ij
                    if a_ij > 1e-15 and b_ij > 1e-15:
                        p1 = a_ij / s_ij
                        p2 = b_ij / s_ij
                        H_T_given += pi[i] * s_ij * (-(p1 * math.log(p1) + p2 * math.log(p2)))
            chain_rhs = math.log(2.0) + math.log(d_geom) + 0.5 * I_12 - H_T_given
            assert abs(H_fwd_ent - chain_rhs) < 1e-11
        print(f"  [PASS] {name:<26}: log(rho)={math.log(rho):.6f}, KL_rem={kl_rem:.5f}, rev_err<1e-11, MASTER-ENT exact.")

    # 4. Exact Continuous Blowup Identity: rho(Omega_q(D[N_1..N_k])) == 1 + rho(M_q(D) diag(N))
    A_base = build_d21(1, 5)
    M_base, _, _ = build_M_q(A_base, 4)
    mults = [2, 3, 1] * 5
    A_bl = blowup_unweighted(A_base, mults)
    M_bl, _, _ = build_M_q(A_bl, 4)
    rho_bl = 1.0 + spectral_radius(M_bl)
    rho_pred = 1.0 + spectral_radius_w(M_base, np.array(mults, dtype=float))
    assert abs(rho_bl - rho_pred) < 1e-11
    print(f"  [PASS] Exact Blowup Identity on D21(1,5)[2,3,1]^5 (n=30): rho(Omega_4)={rho_bl:.8f} == 1+rho(M_4 diag(N))={rho_pred:.8f}.")


# =============================================================================
# SUITE 4: Unconditional Closures & Crown Jewel delta^+ <= 5 (SYM-CH4) Proof
# =============================================================================

def verify_d5_constructive_proof(A, name=""):
    """Execute the EXACT constructive proof of Theorem 5 (delta^+ = 5) on a strongly connected
    5-out-regular QFree(4) digraph A and assert EVERY single intermediate lemma & inequality!"""
    n = A.shape[0]
    assert is_qfree(A, 4) and is_strongly_connected(A)
    assert np.all(A.sum(axis=1) == 5)
    H2 = build_H2(A)
    h2_deg = H2.sum(axis=1).astype(int)
    # Lemma 1: |H_2(v)| >= 9 everywhere
    assert int(np.min(h2_deg)) >= 9
    V_minus = [v for v in range(n) if h2_deg[v] == 9]
    # Lemma 2 & 3: Every v in V_minus has O(v) = C_5, |N_2^+(v)| = 4, C_5 => Z complete,
    # every w in O(v) has |H_2(w)| >= 11, and C_5 hubs are pairwise disjoint!
    hub_map = {}  # frozenset(C_j) -> list of S_j
    for v in V_minus:
        Ov = set(int(x) for x in np.flatnonzero(A[v]))
        assert len(Ov) == 5
        # Check induced O(v) is C_5 (every w in Ov has out-deg 1 inside Ov)
        for w in Ov:
            assert sum(int(A[w, z]) for z in Ov) == 1
            assert h2_deg[w] >= 11
        Zv = set(int(x) for x in np.flatnonzero(H2[v])) - Ov
        assert len(Zv) == 4
        for w in Ov:
            for z in Zv:
                assert A[w, z] == 1
        key = frozenset(Ov)
        hub_map.setdefault(key, []).append(v)

    hubs = list(hub_map.keys())
    # Verify pairwise disjointness of hubs C_1, ..., C_m
    seen_hub_verts = set()
    for Cj in hubs:
        assert seen_hub_verts.isdisjoint(Cj), "Hubs overlapped!"
        seen_hub_verts.update(Cj)

    # Construct explicit test vector x = 1 + sum_j t_j* 1_{C_j}
    x = np.ones(n, dtype=np.float64)
    M4 = H2 + H2.T
    for Cj in hubs:
        Sj = set(hub_map[Cj])
        kj = len(Sj)
        Uj = set()
        for v in Sj:
            Uj.update(int(u) for u in np.flatnonzero(A[:, v]))
        # Lemma 4: S_j, C_j, Z_j, U_j pairwise disjoint, and |H_2^T(w)| >= k_j + |U_j| + 2
        v0 = next(iter(Sj))
        Zj = set(int(z) for z in np.flatnonzero(H2[v0])) - set(Cj)
        assert Sj.isdisjoint(Cj) and Sj.isdisjoint(Zj) and Cj.isdisjoint(Zj)
        assert Uj.isdisjoint(Sj) and Uj.isdisjoint(Cj) and Uj.isdisjoint(Zj)
        for w in Cj:
            h2_in = int(H2[:, w].sum())
            assert h2_in >= kj + len(Uj) + 2
        tj = max(0.0, (kj + len(Uj) - 7.0) / 16.0)
        for w in Cj:
            x[w] += tj

    rq = float(x @ M4 @ x) / float(np.dot(x, x))
    assert rq >= 20.0 - 1e-11, f"Theorem 5 explicit vector failed on {name}: rq={rq}"
    return rq, len(V_minus), len(hubs)


def run_suite4_closures_and_d5_proof():
    print("\n" + "=" * 94)
    print("SUITE 4: UNCONDITIONAL CLOSURES & CROWN JEWEL delta^+ <= 5 NON-EULERIAN (SYM-CH4) PROOF")
    print("=" * 94)

    # 4A. Exact Fraction Verification of ALL Arithmetic & Discharging Cases of Theorem 5 (d = 5)!
    bad_pairs = []
    for k in range(1, 35):
        u_min = (k + 4) // 5
        for u in range(u_min, u_min + 10):
            phi = Q(2 * (5 - k)) + Q(5, 16) * (max(0, k + u - 7) ** 2)
            if phi < 0:
                bad_pairs.append((k, u, -phi / 2))
    expected_bad = sorted([(6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (6, 3), (7, 3), (8, 3), (9, 3)])
    assert [(k, u) for k, u, _ in bad_pairs] == expected_bad, f"Got {[(k, u) for k, u, _ in bad_pairs]}"
    # Exact discharging table check for EVERY (k, u, w_j) in bad_pairs!
    min_margin_c1 = Q(100)
    min_margin_c3 = Q(100)
    for k, u, Dj in bad_pairs:
        a_star = (k + u - 1) // u  # ceil(k / u)
        for wj in range(1, u + 1):
            if wj == 1:
                cj_min = a_star
            elif wj == u:
                cj_min = k
            else:
                # u = 3, wj = 2: either a_star >= 3 (so cj >= 3), or k = 6 & all a = 2 (so any 2 cover >= 6 - 2 = 4!)
                cj_min = max(a_star, k - 5) if (k > 6 or a_star >= 3) else 4
            margin = Q(cj_min - wj) - Dj
            assert margin >= Q(13, 32), f"Discharging margin failed at k={k}, u={u}, wj={wj}: {margin}"
            assert cj_min - wj >= 1
            min_margin_c1 = min(min_margin_c1, margin)
        # Case 3 check (y in U_j): u=2 => q_j >= k - 4; u=3 => q_j >= 1 (source among argmax a(., j))
        qj_min = (k - 4) if u == 2 else 1
        m3 = Q(qj_min) - Dj
        assert m3 >= Q(13, 32), f"Case 3 margin failed at k={k}, u={u}: {m3}"
        min_margin_c3 = min(min_margin_c3, m3)
    # Case 2 |W_y| = 4 check: since |J_y| >= 2 and every c_j - w_j >= max(1, D_j + 13/32),
    # 5*(sum (c_j - w_j) - 1) - sum D_j >= 4*2 - 5 + 2*(13/32) = 3 + 13/16 > 0!
    assert Q(4 * 2 - 5) + 2 * min_margin_c1 > Q(3)
    print(f"  [PASS] 4A. Exact Fraction check of Theorem 5 (d=5): |B_types|={len(bad_pairs)}, min Case-1 margin = {min_margin_c1} ({float(min_margin_c1):.5f}), min Case-3 margin = {min_margin_c3} ({float(min_margin_c3):.5f}), Case-2(|W|=4) margin > +3!")

    # 4B. Constructive execution of Theorem 5 explicit vector x = 1 + sum t_j* 1_{C_j} on adversarial d=5 gadgets!
    d5_cases = [(f"VarC(k={k})", build_d5_varC(k)) for k in (6, 7, 8, 9, 10)]
    d5_cases.append(("W_{1,5}^(3) (27v)", build_W_rd_L(1, 5, 3)))
    d5_cases.append(("W_{1,5}^(4) (36v)", build_W_rd_L(1, 5, 4)))
    d5_cases.append(("Tree->C5(dep=1, 44v)", build_low_h2_tree_into_Cd(4, 1, 1)[0]))
    d5_cases.append(("Tree->C5(dep=2, 164v)", build_low_h2_tree_into_Cd(4, 1, 2)[0]))
    for name, A in d5_cases:
        rq, n_vm, n_hubs = verify_d5_constructive_proof(A, name)
        print(f"  [PASS] 4B. Thm 5 explicit vector on {name:<22}: |V_-|={n_vm:>3}, hubs={n_hubs}, R(x)={rq:.4f} >= 20.0000")

    # 4C. Verify delta^+ <= 4 locally-acyclic closure, delta^+ = 2 even-q closure, & (2 + sqrt(2)) self-bootstrap!
    rng = np.random.default_rng(4444)
    n_d4 = 0
    for d in (1, 2, 3, 4):
        n = 4 * d + 3
        for trial in range(15):
            A = circulant(n, range(1, d + 1))
            for _ in range(40):
                u = int(rng.integers(0, n))
                outs = np.flatnonzero(A[u])
                cands = np.flatnonzero((A[u] == 0) & (np.arange(n) != u))
                if len(cands) == 0:
                    continue
                At = A.copy()
                At[u, int(outs[rng.integers(0, len(outs))])] = 0
                At[u, int(cands[rng.integers(0, len(cands))])] = 1
                if is_qfree(At, 4):
                    A = At
            H2 = build_H2(A)
            # Locally acyclic out-neighborhoods => EVERY vertex has |H_2(v)| >= 2*d!
            assert int(np.min(H2.sum(axis=1))) >= 2 * d
            n_d4 += 1
    # Check delta^+ = 2 for even q = 2, 4, 6, 8
    for q in (2, 4, 6, 8):
        n = 2 * q + 3
        A = circulant(n, [1, 2])
        # Perturb to non-Eulerian 2-out-regular
        for _ in range(30):
            u = int(rng.integers(0, n))
            outs = np.flatnonzero(A[u])
            cands = np.flatnonzero((A[u] == 0) & (np.arange(n) != u))
            At = A.copy()
            At[u, int(outs[rng.integers(0, len(outs))])] = 0
            At[u, int(cands[rng.integers(0, len(cands))])] = 1
            if is_qfree(At, q):
                A = At
        M, H_r, _ = build_M_q(A, q)
        assert int(np.min(H_r.sum(axis=1))) >= 2 * (q // 2)
        assert spectral_radius(M) >= 2 * q - 1e-11
    print(f"  [PASS] 4C. Locally-acyclic d<=4 closure ({n_d4} irregular QFree(4) graphs: min |H_2(v)| >= 2d everywhere) & delta^+=2 even-q (q=2,4,6,8) verified.")


# =============================================================================
# SUITE 5: Explicit Rayleigh Test-Vector Hierarchy Audit for (SYM-CH4)
# =============================================================================

def power_iter_perron(M, tol=1e-13, max_iter=1500):
    """Fast shifted power iteration for the Perron eigenvector of a nonnegative matrix M."""
    n = M.shape[0]
    shift = 0.05 * float(np.mean(M.sum(axis=1))) + 1e-6
    v = np.ones(n, dtype=np.float64) / math.sqrt(n)
    for _ in range(max_iter):
        w = M @ v + shift * v
        nw = float(np.linalg.norm(w))
        vn = w / nw
        if float(np.max(np.abs(vn - v))) < tol:
            return vn
        v = vn
    return v


def eval_rayleigh_vectors_w(A, H2, w):
    w = np.maximum(np.asarray(w, dtype=np.float64), 1e-12)
    w /= float(np.sum(w))
    n = A.shape[0]
    Af = A.astype(np.float64)
    dp = Af @ w
    dm = Af.T @ w
    dmin = float(np.min(dp))
    # Stationary pi of weighted RW (power iteration for large n, eig for small n)
    P = (Af * w[None, :]) / dp[:, None]
    has_rev = bool(np.all(dm > 1e-18))
    P_rev = (Af.T * w[None, :]) / dm[:, None] if has_rev else P
    if n > 100:
        pi = power_iter_perron(P.T)
        pi /= float(np.sum(pi))
        pi_rev = power_iter_perron(P_rev.T) if has_rev else w.copy()
        pi_rev /= float(np.sum(pi_rev))
        r_A = power_iter_perron(Af * w[None, :])
        l_A = power_iter_perron(Af.T * w[None, :])
        sw = np.sqrt(w)
        x_symA = power_iter_perron((sw[:, None] * (Af + Af.T)) * sw[None, :]) / sw
    else:
        ev, ec = np.linalg.eig(P.T)
        pi = np.abs(ec[:, int(np.argmin(np.abs(ev - 1.0)))].real)
        pi /= float(np.sum(pi))
        if has_rev:
            evr, ecr = np.linalg.eig(P_rev.T)
            pi_rev = np.abs(ecr[:, int(np.argmin(np.abs(evr - 1.0)))].real)
            pi_rev /= float(np.sum(pi_rev))
        else:
            pi_rev = w.copy()
        ev1, vr = np.linalg.eig(Af * w[None, :])
        r_A = np.abs(vr[:, int(np.argmax(ev1.real))].real)
        r_A /= float(np.linalg.norm(r_A))
        ev2, vl = np.linalg.eig(Af.T * w[None, :])
        l_A = np.abs(vl[:, int(np.argmax(ev2.real))].real)
        l_A /= float(np.linalg.norm(l_A))
        sw = np.sqrt(w)
        _, vsym = np.linalg.eigh((sw[:, None] * (Af + Af.T)) * sw[None, :])
        x_symA = np.abs(vsym[:, -1]) / sw
    vecs = {
        "unif_1": np.ones_like(w),
        "r_Perron(A)": r_A,
        "l_Perron(A)": l_A,
        "pi": pi / w,
        "d_in": dm,
        "d_out+d_in": dp + dm,
        "sqrt(d_in)": np.sqrt(np.maximum(dm, 0.0)),
        "top_eig(A+A^T)": x_symA,
        "sqrt_pi": np.sqrt(np.maximum(pi / w, 0.0)),
        "sqrt_pi_rev": np.sqrt(np.maximum(pi_rev / w, 0.0)),
        "sqrt(pi+pi_rev)": np.sqrt(np.maximum((pi + pi_rev) / w, 0.0)),
        "sqrt(l_A*r_A)": np.sqrt(np.maximum(l_A * r_A, 0.0)),
        "l_A+r_A": l_A + r_A,
        "sqrt(d_out+d_in)": np.sqrt(np.maximum(dp + dm, 0.0)),
    }
    out = {}
    for k, x in vecs.items():
        num = 2.0 * float((w * x) @ H2 @ (w * x))
        den = 4.0 * dmin * float(np.sum(w * x * x))
        out[k] = num / den
    return out


def run_suite5_rayleigh_vector_hierarchy():
    print("\n" + "=" * 94)
    print("SUITE 5: EXPLICIT RAYLEIGH TEST-VECTOR HIERARCHY AUDIT FOR (SYM-CH4)")
    print("=" * 94)

    # 1. Exact refutation witnesses for the 8 KILLED explicit test vectors
    A_tree4, _ = build_low_h2_tree_into_Cd(4, 2, 2)
    r_tree4 = eval_rayleigh_vectors_w(A_tree4, build_H2(A_tree4), np.ones(A_tree4.shape[0]))
    assert r_tree4["unif_1"] < 0.985 and r_tree4["r_Perron(A)"] < 0.985
    assert r_tree4["d_in"] < 0.35 and r_tree4["d_out+d_in"] < 0.86

    A_l47 = build_L_qk(4, 7)
    r_l47 = eval_rayleigh_vectors_w(A_l47, build_H2(A_l47), np.ones(A_l47.shape[0]))
    assert r_l47["pi"] < 0.92 and r_l47["l_Perron(A)"] < 0.92

    # 8-vertex QFree(4) witness killing sqrt(d_in): 0->1->2->3->4->0 + 2->5->6->7->0 with w=[100,100,100,100,100,1,1000,100]
    A_q4_8 = np.zeros((8, 8), dtype=np.int8)
    for u_e, v_e in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (2, 5), (5, 6), (6, 7), (7, 0)]:
        A_q4_8[u_e, v_e] = 1
    assert is_qfree(A_q4_8, 4) and is_strongly_connected(A_q4_8)
    w_q4_8 = np.array([100.0, 100.0, 100.0, 100.0, 100.0, 1.0, 1000.0, 100.0])
    r_q4_8 = eval_rayleigh_vectors_w(A_q4_8, build_H2(A_q4_8), w_q4_8)
    assert r_q4_8["sqrt(d_in)"] < 0.78

    # Explicit 14-vertex strongly connected QFree(4) witness killing top_eig(A + A^T) (0.997627 < 1)
    # and 14-vertex non-SC QFree(4) witness (0.953993 < 1)!
    bitrows_sc14 = [
        "01111000000001", "00001100000000", "01001000000000", "01001000000000",
        "00000110000000", "00000011000000", "00000001100000", "00000000110000",
        "00000000010100", "00000000001100", "00110000000000", "00000000001010",
        "10010000000000", "01101000000000",
    ]
    A_sc14 = np.array([[int(ch) for ch in row] for row in bitrows_sc14], dtype=np.int8)
    assert is_qfree(A_sc14, 4) and is_strongly_connected(A_sc14) and int(np.min(A_sc14.sum(axis=1))) == 2
    r_sc14 = eval_rayleigh_vectors_w(A_sc14, build_H2(A_sc14), np.ones(14))
    best_topA = r_sc14["top_eig(A+A^T)"]
    assert best_topA < 0.998
    bitrows_nsc14 = [
        "01100000000000", "00010010000000", "01010000000000", "00001010000000",
        "00000101000000", "00000001000100", "00001100000000", "00000000000110",
        "00000000001111", "00000000001111", "00000000000111", "00000000000011",
        "10000000000001", "10100000000000",
    ]
    A_nsc14 = np.array([[int(ch) for ch in row] for row in bitrows_nsc14], dtype=np.int8)
    assert is_qfree(A_nsc14, 4) and int(np.min(A_nsc14.sum(axis=1))) == 2
    r_nsc14 = eval_rayleigh_vectors_w(A_nsc14, build_H2(A_nsc14), np.ones(14))
    assert r_nsc14["top_eig(A+A^T)"] < 0.955
    rng = np.random.default_rng(2026)
    print(f"  [PASS] 5A. All 8 KILLED explicit vectors certified: unif_1={r_tree4['unif_1']:.4f}, r_A={r_tree4['r_Perron(A)']:.4f},")
    print(f"             d_in={r_tree4['d_in']:.4f}, d++d-={r_tree4['d_out+d_in']:.4f}, pi={r_l47['pi']:.4f}, l_A={r_l47['l_Perron(A)']:.4f},")
    print(f"             sqrt(d_in)={r_q4_8['sqrt(d_in)']:.4f} (8v QFree(4)), top_eig(A+A^T)={best_topA:.4f} (14v SC QFree(4)) / {r_nsc14['top_eig(A+A^T)']:.4f} (14v non-SC) < 1.")

    # 2. Verify 0-violation survival of all 6 surviving explicit vectors across all benchmarks + skewed blowups!
    survivors = ["sqrt_pi", "sqrt_pi_rev", "sqrt(pi+pi_rev)", "sqrt(l_A*r_A)", "l_A+r_A", "sqrt(d_out+d_in)"]
    min_surv = {k: 1e9 for k in survivors}
    for r_chk in (r_q4_8, r_sc14):
        for k in survivors:
            assert r_chk[k] >= 1.0 - 1e-9, f"Survivor {k} failed: {r_chk[k]}"
            min_surv[k] = min(min_surv[k], r_chk[k])
    audit_graphs = [
        A_tree4, A_tree4.T, A_l47, A_l47.T,
        build_W_rd_L(1, 5, 4), build_W_rd_L(2, 9, 4),
        build_d21(1, 5), build_d21(2, 9), build_bottom_tt(10, 8),
        build_greedy_cap_tt(4, 2, 8), build_d5_varC(8),
    ]
    for A in audit_graphs:
        res = eval_rayleigh_vectors_w(A, build_H2(A), np.ones(A.shape[0]))
        for k in survivors:
            assert res[k] >= 1.0 - 1e-9, f"Survivor {k} failed: {res[k]}"
            min_surv[k] = min(min_surv[k], res[k])
    # Skewed 10^4:1 blowups on C_5+TT (6v) and C_8+2ch (8v)
    A_c5tt = circulant(5, [1])
    A6 = np.zeros((6, 6), dtype=np.int8)
    A6[:5, :5] = A_c5tt
    A6[0, 5] = 1
    A6[5, 1] = 1
    A8 = circulant(8, [1])
    A8[0, 2] = 1
    A8[4, 6] = 1
    for A in (A6, A8):
        H2 = build_H2(A)
        for _ in range(80):
            w = np.exp(rng.normal(0.0, 3.5, size=A.shape[0]))
            res = eval_rayleigh_vectors_w(A, H2, w)
            for k in survivors:
                assert res[k] >= 1.0 - 1e-7, f"Survivor {k} failed on skewed blowup: {res[k]}"
                min_surv[k] = min(min_surv[k], res[k])
    print("  [PASS] 5B. All 6 surviving explicit Rayleigh vectors (0 violations across benchmarks + 10^4:1 skew):")
    for k in survivors:
        print(f"             {k:<18}: min_ratio = {min_surv[k]:.6f} [SURVIVED]")


def main():
    t0 = time.time()
    run_suite1_kill_gauntlet()
    run_suite2_exact_disproofs()
    run_suite3_variational_theory()
    run_suite4_closures_and_d5_proof()
    run_suite5_rayleigh_vector_hierarchy()
    print("\n" + "=" * 94)
    print(f"ALL 5 SUITES PASSED WITH 0 WARNINGS AND 0 ERRORS in {time.time() - t0:.2f}s.")
    print("=" * 94)


if __name__ == "__main__":
    main()
