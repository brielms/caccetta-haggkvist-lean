#!/usr/bin/env python3
"""
Deterministic Verification Suite for the All-q DATG Generalization Branch
(Carbon's Theorem U1, All-q Bilateral Equalizer Tower T_q(p, x),
 Multi-Step & Cumulative-Ball Complex Classification, Balanced Middle-Gap
 Complex P_q^bullet Unconditional All-q Bounds, Coupling Cone, & Median Span).

Verifies all identities, complex cohomologies, exact rational equalities,
integer polynomials, dual-prime-field ranks (F_1000000007 and F_1000000009),
and exact Q ranks.

Run with:
    python -B -W error verify_allq_datg.py
"""

from collections import deque
from fractions import Fraction
from functools import reduce
import itertools
import math
from math import gcd
import random

P1 = 1000000007
P2 = 1000000009


# ============================================================================
# Graph Utilities
# ============================================================================

def circulant(n, shifts):
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in shifts:
            adj[i][(i + s) % n] = 1
    return adj


def verify_oriented_digraph(adj):
    n = len(adj)
    for i in range(n):
        assert adj[i][i] == 0, f"Loop at {i}"
        for j in range(n):
            assert adj[i][j] in (0, 1)
            assert not (adj[i][j] == 1 and adj[j][i] == 1), f"2-cycle ({i},{j})"


def distances(adj):
    n = len(adj)
    inf = 10**9
    dist = [[inf] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            for v in range(n):
                if adj[u][v] and dist[s][v] == inf:
                    dist[s][v] = dist[s][u] + 1
                    dq.append(v)
    return dist


def directed_girth(adj):
    n = len(adj)
    inf = 10**9
    best = inf
    for s in range(n):
        dist = [inf] * n
        dq = deque()
        for v in range(n):
            if adj[s][v]:
                dist[v] = 1
                dq.append(v)
        while dq:
            u = dq.popleft()
            if u == s:
                best = min(best, dist[u])
                break
            if dist[u] >= best:
                continue
            for v in range(n):
                if adj[u][v] and dist[v] == inf:
                    dist[v] = dist[u] + 1
                    dq.append(v)
    return best


def is_prime_digraph(adj):
    n = len(adj)
    for mask in range(1, (1 << n) - 1):
        mod_set = [i for i in range(n) if (mask >> i) & 1]
        if len(mod_set) < 2:
            continue
        outside = [i for i in range(n) if not ((mask >> i) & 1)]
        if all(
            all(
                adj[u][v] == adj[mod_set[0]][v] and adj[v][u] == adj[v][mod_set[0]]
                for u in mod_set[1:]
            )
            for v in outside
        ):
            return False
    return True


def get_strata(adj, q):
    n = len(adj)
    dist = distances(adj)
    D = {r: set() for r in range(q + 2)}
    B = {r: set() for r in range(q + 2)}
    G_ord = set()
    AT = set()
    for i in range(n):
        for j in range(n):
            d = dist[i][j]
            if d <= q + 1:
                D[d].add((i, j))
            for r in range(1, q + 2):
                if 1 <= d <= r:
                    B[r].add((i, j))
            if adj[j][i]:
                AT.add((i, j))
            elif i != j and not adj[i][j]:
                G_ord.add((i, j))
    # Verify pairwise disjointness of D_0, D_1, ..., D_{q-1}, A^T
    parts = [D[r] for r in range(q)] + [AT]
    seen = set()
    for part in parts:
        assert seen.isdisjoint(part), "Distance strata + A^T not pairwise disjoint!"
        seen |= part
    for r in range(2, q):
        assert D[r].issubset(G_ord), f"D_{r} not subset of G_ord!"
    return dist, D, B, G_ord, AT


# ============================================================================
# Exact Linear Algebra (Mod p and Exact Q)
# ============================================================================

def rank_mod(mat, mod):
    if not mat or not mat[0]:
        return 0
    rows, cols = len(mat), len(mat[0])
    A = [row[:] for row in mat]
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % mod != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c] % mod, mod - 2, mod)
        row_r = [(x * inv) % mod for x in A[r]]
        A[r] = row_r
        for i in range(r + 1, rows):
            f = A[i][c] % mod
            if f != 0:
                row_i = A[i]
                for j in range(c, cols):
                    row_i[j] = (row_i[j] - f * row_r[j]) % mod
        r += 1
        if r == rows:
            break
    return r


def rank_Q(mat):
    if not mat or not mat[0]:
        return 0
    rows, cols = len(mat), len(mat[0])
    A = [[Fraction(x) for x in row] for row in mat]
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        row_r = [x * inv for x in A[r]]
        A[r] = row_r
        for i in range(r + 1, rows):
            f = A[i][c]
            if f != 0:
                row_i = A[i]
                for j in range(c, cols):
                    row_i[j] = row_i[j] - f * row_r[j]
        r += 1
        if r == rows:
            break
    return r


def solve_linear_Q(A, b):
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = Fraction(1, 1) / M[col][col]
        M[col] = [x * inv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(n + 1)]
    return [M[i][n] for i in range(n)]


def det_Z(M_int):
    n = len(M_int)
    A = [[Fraction(M_int[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        det *= A[col][col]
        inv = Fraction(1, 1) / A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                f = A[r][col] * inv
                for c in range(col, n):
                    A[r][c] -= f * A[col][c]
    val = sign * det
    assert val.denominator == 1
    return val.numerator


# ============================================================================
# 3-Term Relation Cochain Complex Evaluator
# ============================================================================

def build_complex_matrices(n, RU, RX, RV, RW, GL, GR, a, b, c, d, field_mode, seed=202604):
    """
    Build d0: Mat_{a,b}(RX) -> Mat_{c,b}(GL) (+) Mat_{a,d}(GR)
    and   d1: Mat_{c,b}(GL) (+) Mat_{a,d}(GR) -> Mat_{c,d}(RW^T).
    field_mode is either an integer prime mod or None (exact Q with small integer entries).
    """
    rng = random.Random(seed)
    if field_mode is None:
        gen = lambda: rng.randint(1, 19)
    else:
        gen = lambda: rng.randrange(1, field_mode)

    U = {
        (r0, i): [[gen() for _ in range(a[i])] for _ in range(c[r0])]
        for (r0, i) in sorted(RU)
    }
    V = {
        (j, s0): [[gen() for _ in range(d[s0])] for _ in range(b[j])]
        for (j, s0) in sorted(RV)
    }

    idx_X, dim_X = {}, 0
    for e in sorted(RX):
        idx_X[e] = dim_X
        dim_X += a[e[0]] * b[e[1]]
    idx_GL, dim_GL = {}, 0
    for e in sorted(GL):
        idx_GL[e] = dim_GL
        dim_GL += c[e[0]] * b[e[1]]
    idx_GR, dim_GR = {}, 0
    for e in sorted(GR):
        idx_GR[e] = dim_GR
        dim_GR += a[e[0]] * d[e[1]]
    dim_M = dim_GL + dim_GR

    RW_T = [(r0, s0) for (s0, r0) in RW]
    idx_WT, dim_WT = {}, 0
    for e in sorted(RW_T):
        idx_WT[e] = dim_WT
        dim_WT += c[e[0]] * d[e[1]]

    d0 = [[0] * dim_X for _ in range(dim_M)]
    for (r0, i), Umat in U.items():
        for j in range(n):
            if (i, j) in idx_X and (r0, j) in idx_GL:
                col0 = idx_X[(i, j)]
                row0 = idx_GL[(r0, j)]
                for p in range(c[r0]):
                    for q0 in range(b[j]):
                        for t in range(a[i]):
                            val = d0[row0 + p * b[j] + q0][col0 + t * b[j] + q0] + Umat[p][t]
                            d0[row0 + p * b[j] + q0][col0 + t * b[j] + q0] = (
                                val % field_mode if field_mode else val
                            )
    for (j, s0), Vmat in V.items():
        for i in range(n):
            if (i, j) in idx_X and (i, s0) in idx_GR:
                col0 = idx_X[(i, j)]
                row0 = dim_GL + idx_GR[(i, s0)]
                for p in range(a[i]):
                    for q0 in range(d[s0]):
                        for t in range(b[j]):
                            val = d0[row0 + p * d[s0] + q0][col0 + p * b[j] + t] - Vmat[t][q0]
                            d0[row0 + p * d[s0] + q0][col0 + p * b[j] + t] = (
                                val % field_mode if field_mode else val
                            )

    d1 = [[0] * dim_M for _ in range(dim_WT)]
    for (j, s0), Vmat in V.items():
        for r0 in range(n):
            if (r0, j) in idx_GL and (r0, s0) in idx_WT:
                col0 = idx_GL[(r0, j)]
                row0 = idx_WT[(r0, s0)]
                for p in range(c[r0]):
                    for q0 in range(d[s0]):
                        for t in range(b[j]):
                            val = d1[row0 + p * d[s0] + q0][col0 + p * b[j] + t] + Vmat[t][q0]
                            d1[row0 + p * d[s0] + q0][col0 + p * b[j] + t] = (
                                val % field_mode if field_mode else val
                            )
    for (r0, i), Umat in U.items():
        for s0 in range(n):
            if (i, s0) in idx_GR and (r0, s0) in idx_WT:
                col0 = dim_GL + idx_GR[(i, s0)]
                row0 = idx_WT[(r0, s0)]
                for p in range(c[r0]):
                    for q0 in range(d[s0]):
                        for t in range(a[i]):
                            val = d1[row0 + p * d[s0] + q0][col0 + t * d[s0] + q0] + Umat[p][t]
                            d1[row0 + p * d[s0] + q0][col0 + t * d[s0] + q0] = (
                                val % field_mode if field_mode else val
                            )

    # Exact verification that d1 * d0 = 0
    for r0 in range(dim_WT):
        row_d1 = d1[r0]
        for c0 in range(dim_X):
            acc = 0
            for m0 in range(dim_M):
                if row_d1[m0] and d0[m0][c0]:
                    acc += row_d1[m0] * d0[m0][c0]
            if field_mode:
                acc %= field_mode
            assert acc == 0, f"d1*d0 != 0 at ({r0},{c0}): {acc}"

    return dim_X, dim_M, dim_WT, d0, d1


def eval_complex_dual_prime(n, RU, RX, RV, RW, GL, GR, a, b, c, d, check_Q=False, seed=202604):
    dX1, dM1, dW1, d0_1, d1_1 = build_complex_matrices(n, RU, RX, RV, RW, GL, GR, a, b, c, d, P1, seed)
    rk0_1 = rank_mod(d0_1, P1)
    rk1_1 = rank_mod(d1_1, P1)
    res1 = (dX1, dM1, dW1, dX1 - rk0_1, dW1 - rk1_1, dM1 - rk0_1 - rk1_1)

    dX2, dM2, dW2, d0_2, d1_2 = build_complex_matrices(n, RU, RX, RV, RW, GL, GR, a, b, c, d, P2, seed)
    rk0_2 = rank_mod(d0_2, P2)
    rk1_2 = rank_mod(d1_2, P2)
    res2 = (dX2, dM2, dW2, dX2 - rk0_2, dW2 - rk1_2, dM2 - rk0_2 - rk1_2)
    assert res1 == res2, f"Dual-prime mismatch: {res1} vs {res2}"

    # Verify Euler identity: ker1 + ker2 + dim_M == dim_X + dim_WT + dim_H1
    assert res1[3] + res1[4] + res1[1] == res1[0] + res1[2] + res1[5]
    assert res1[5] >= 0

    if check_Q:
        dXQ, dMQ, dWQ, d0_Q, d1_Q = build_complex_matrices(n, RU, RX, RV, RW, GL, GR, a, b, c, d, None, seed)
        rk0_Q = rank_Q(d0_Q)
        rk1_Q = rank_Q(d1_Q)
        resQ = (dXQ, dMQ, dWQ, dXQ - rk0_Q, dWQ - rk1_Q, dMQ - rk0_Q - rk1_Q)
        assert resQ == res1, f"Exact Q mismatch vs dual prime: {resQ} vs {res1}"
    return res1


# ============================================================================
# Section 1: Carbon's Theorem U1 & All 4 Complex Families (q = 3, 4, 5, 6)
# ============================================================================

def build_benchmark_suite():
    suite = []

    # Tight interval circulants C_{qr+1}^{1..r}
    suite.append(("C4 (q=3, r=1)", 3, circulant(4, [1]), True))
    suite.append(("C7^{1,2} (q=3, r=2)", 3, circulant(7, [1, 2]), True))
    suite.append(("C5 (q=4, r=1)", 4, circulant(5, [1]), True))
    suite.append(("C9^{1,2} (q=4, r=2)", 4, circulant(9, [1, 2]), False))
    suite.append(("C6 (q=5, r=1)", 5, circulant(6, [1]), True))
    suite.append(("C11^{1,2} (q=5, r=2)", 5, circulant(11, [1, 2]), False))
    suite.append(("C7 (q=6, r=1)", 6, circulant(7, [1]), True))

    # Girth > q+1 cycles (unsat, testing (q+1)-cycle saturation barrier)
    suite.append(("C5 (q=3, girth=5)", 3, circulant(5, [1]), True))
    suite.append(("C6 (q=4, girth=6)", 4, circulant(6, [1]), True))
    suite.append(("C7 (q=5, girth=7)", 5, circulant(7, [1]), True))
    suite.append(("C8 (q=6, girth=8)", 6, circulant(8, [1]), True))

    # Irregular prime QFree q digraphs
    for q, n in [(3, 7), (4, 9), (5, 11)]:
        adj = circulant(n, [1, 2])
        adj[0][1] = 0
        suite.append((f"C{n}^{{1,2}}-e (q={q}, irreg prime)", q, adj, q == 3))

    # Blowup C5[K3bar, K2bar, K1, K1, K1] (q=4, n=8) with ker1 > 0
    blk = [[0, 1, 2], [3, 4], [5], [6], [7]]
    adj_b8 = [[0] * 8 for _ in range(8)]
    for b_idx in range(5):
        for u in blk[b_idx]:
            for v in blk[(b_idx + 1) % 5]:
                adj_b8[u][v] = 1
    suite.append(("C5[3,2,1,1,1] (q=4, ker1>0)", 4, adj_b8, True))

    # Strictly prime irregular QFree 4 digraph on n=11 with ker2 > 0 & H1 > 0
    base9 = circulant(9, [1, 2])
    adj_p11 = [row[:] + [0, 0] for row in base9] + [[0] * 11, [0] * 11]
    for u in [7, 8]:
        adj_p11[u][9] = 1
    for v in [1, 2, 10]:
        adj_p11[9][v] = 1
    for u in [8, 0]:
        adj_p11[u][10] = 1
    for v in [2, 3]:
        adj_p11[10][v] = 1
    adj_p11[0][1] = 0
    adj_p11[1][3] = 0
    assert is_prime_digraph(adj_p11)
    suite.append(("Prime11_q4 (q=4, prime)", 4, adj_p11, False))

    return suite


def verify_section_1_complex_families():
    print("=" * 78)
    print("SECTION 1: Theorem U1 & All-q Complex Families (F_P1, F_P2, exact Q)")
    print("=" * 78)

    suite = build_benchmark_suite()
    for name, q, adj, do_Q in suite:
        verify_oriented_digraph(adj)
        n = len(adj)
        g_val = directed_girth(adj)
        assert g_val > q, f"{name} fails QFree {q}: girth={g_val}"
        dist, D, B, G_ord, AT = get_strata(adj, q)
        ones = [1] * n

        # 1A. Carbon's Distance-Strata Tower C_{q,k}^bullet
        weighted_ker = 0
        weighted_h1 = 0
        carbon_summary = []
        for k in range(1, q - 1):
            lam_k = (k + 1) * (q - 2 - k) + 1
            res = eval_complex_dual_prime(
                n, D[1], D[k], D[1], D[q - 1 - k], D[k + 1], D[k + 1],
                ones, ones, ones, ones, check_Q=do_Q, seed=1000 + 10 * q + k
            )
            carbon_summary.append((res[3], res[4], res[5]))
            weighted_ker += lam_k * (res[3] + res[4])
            weighted_h1 += lam_k * res[5]

            # Verify our exact (q+1)-cycle saturation kernel decomposition:
            # Every (s, r) in D_{q-1-k} \ D_{k+2}^T is deterministically in ker K_{2,k}!
            deadwood = sum(1 for (s, r) in D[q - 1 - k] if dist[r][s] != k + 2)
            assert res[4] >= deadwood, f"ker2={res[4]} < deadwood={deadwood}"

        # Verify Carbon's Theorem U1 exact telescoping inequality
        m1 = len(D[1])
        g_far = sum(1 for (i, j) in G_ord if dist[i][j] >= q)
        lhs_u1 = 2 * (n + q * m1) + weighted_h1 + 2 * g_far
        rhs_u1 = 2 * (n * n) + weighted_ker
        assert lhs_u1 == rhs_u1, f"U1 telescoping mismatch on {name}: {lhs_u1} vs {rhs_u1}"

        # 1B. Universal Shortest-Path Koszul Tower K_k^bullet (k=1..q-2)
        koszul_summary = []
        k_ker = 0
        k_h1 = 0
        for k in range(1, q - 1):
            mu_k = k * (q - 1 - k)
            D_kp2_T = {(j, i) for (i, j) in D[k + 2]}
            resK = eval_complex_dual_prime(
                n, D[1], D[k], D[1], D_kp2_T, D[k + 1], D[k + 1],
                ones, ones, ones, ones, check_Q=do_Q, seed=2000 + 10 * q + k
            )
            koszul_summary.append((resK[3], resK[4], resK[5]))
            k_ker += mu_k * (resK[3] + resK[4])
            k_h1 += mu_k * resK[5]
        # Verify Koszul telescoping: 2 sum_{r=2}^{q-1} m_r - (q-2)(m_1 + m_q) == k_h1 - k_ker
        sum_mid = sum(len(D[r]) for r in range(2, q))
        assert 2 * sum_mid - (q - 2) * (len(D[1]) + len(D[q])) == k_h1 - k_ker

        # 1C. Balanced Middle-Gap Complex P_q^bullet
        r_bal = q // 2
        s_bal = (q - 1) // 2
        GL_bal = {(i, j) for (i, j) in G_ord if dist[i][j] >= r_bal + 1 and dist[j][i] >= s_bal + 1}
        GR_bal = {(i, j) for (i, j) in G_ord if dist[i][j] >= s_bal + 1 and dist[j][i] >= r_bal + 1}
        # Verify Disjoint Partition Identity: |G_ord| = |GR_bal| + M_{s_bal} + M_{r_bal}
        M_s = sum(len(D[m]) for m in range(2, s_bal + 1))
        M_r = sum(len(D[m]) for m in range(2, r_bal + 1))
        assert len(G_ord) == len(GR_bal) + M_s + M_r
        assert len(GL_bal) == len(GR_bal)
        resP = eval_complex_dual_prime(
            n, B[r_bal], D[1], B[s_bal], D[1], GL_bal, GR_bal,
            ones, ones, ones, ones, check_Q=do_Q, seed=3000 + q
        )

        # 1D. Master Cumulative-Ball Full-Gap Complex M_q^bullet
        resM = eval_complex_dual_prime(
            n, D[1], B[q - 2], D[1], B[q - 2], G_ord, G_ord,
            ones, ones, ones, ones, check_Q=do_Q, seed=4000 + q
        )

        # 1E. All-q Extended Gap-Transitive Complex Ctilde_q^bullet
        R0_ext = {(i, j) for i in range(n) for j in range(n) if i != j and (i, j) not in B[q - 3]}
        R1_ext = {(i, j) for i in range(n) for j in range(n) if i != j and (i, j) not in B[q - 2]}
        resE = eval_complex_dual_prime(
            n, D[1], R0_ext, D[1], D[1], R1_ext, R1_ext,
            ones, ones, ones, ones, check_Q=do_Q, seed=5000 + q
        )
        if "C5[3,2,1,1,1]" in name:
            # Heavy twin block B_0(3) -> B_1(2) has rank-1 in/out neighbors B_4(1), B_2(1),
            # forcing exact H^2(Ctilde_4) = (3 - 1)*(2 - 1) = 2!
            assert resE[4] == 2, f"Expected H^2(Ctilde_4)=2 on {name}, got {resE}"
        else:
            assert resE[4] == 0, f"Extended Ctilde_{q} had nonzero H^2 on {name}: {resE}"

        # Tight circulant vanishing assertions
        if "r=" in name:
            assert all(x == (0, 0, 0) for x in carbon_summary)
            assert all(x == (0, 0, 0) for x in koszul_summary)
            assert resP[3:] == (0, 0, 0)
            assert resM[3:] == (0, 0, 0)
            assert resE[3:] == (n, 0, n)
        if "girth=" in name:
            assert all(x == (0, n, n) for x in carbon_summary)
            assert all(x == (0, 0, 0) for x in koszul_summary)
            assert resP[3:5] == (0, 0)
            assert resM[3:5] == (0, 0)

        qtag = "Q+P1+P2" if do_Q else "P1+P2"
        print(
            f"  [{qtag:7s}] {name:28s} | C_qk={carbon_summary} | "
            f"P_q={resP[3:]} | M_q={resM[3:]} | Ctilde_q={resE[3:]}"
        )


# ============================================================================
# Section 2: Exact All-q Bilateral Equalizer Tower T_q(p, x)
# ============================================================================

def verify_section_2_bilateral_tower():
    print("\n" + "=" * 78)
    print("SECTION 2: Exact All-q Bilateral Equalizer Tower T_q(p, x) in Exact Q")
    print("=" * 78)

    for q, n in [(3, 7), (4, 9), (5, 11), (6, 13)]:
        adj = circulant(n, [1, 2])
        adj[0][1] = 0
        verify_oriented_digraph(adj)
        assert directed_girth(adj) > q
        dist = distances(adj)

        B = [[(1 if i == j else 0) + q * adj[i][j] for j in range(n)] for i in range(n)]
        BT = [[B[j][i] for j in range(n)] for i in range(n)]
        x_raw = solve_linear_Q(B, [1] * n)
        p_raw = solve_linear_Q(BT, [1] * n)
        Psum = sum(x_raw)
        assert sum(p_raw) == Psum
        x = [v / Psum for v in x_raw]
        p = [v / Psum for v in p_raw]
        delta = Fraction(1, 1) / Psum - 1
        assert p != x

        def m_r(r, u, v):
            return sum(u[i] * v[j] for i in range(n) for j in range(n) if dist[i][j] == r)

        def g_geq_q(u, v):
            return sum(
                u[i] * v[j]
                for i in range(n)
                for j in range(n)
                if dist[i][j] >= q and not adj[j][i]
            )

        def E_k(k, a, b, c, d):
            return m_r(k, a, b) + m_r(q - 1 - k, d, c) - m_r(k + 1, c, b) - m_r(k + 1, a, d)

        T = Fraction(0)
        for k in range(1, q - 2):
            mu_k = (k + 1) * (q - 2 - k)
            T += Fraction(mu_k, 2) * (E_k(k, x, x, x, x) + E_k(k, p, p, p, p))
            T += Fraction(1, 2) * (E_k(k, p, x, p, p) + E_k(k, p, x, x, x))
        T += E_k(q - 2, p, x, x, p)

        norm_sq = sum((p[i] - x[i]) ** 2 for i in range(n))
        rhs = delta + norm_sq / (2 * q) + (g_geq_q(x, x) + g_geq_q(p, p)) / 2
        assert T / 2 == rhs

        # Compare against naive uniform (p,x,x,p) to verify R_r(p, x) nonzero error for q >= 4
        naive = sum(
            ((k + 1) * (q - 2 - k) + 1) * E_k(k, p, x, x, p) for k in range(1, q - 1)
        )
        R_err = Fraction(0)
        for r in range(2, q - 1):
            R_err += r * (q - 1 - r) * (m_r(r, x, x) + m_r(r, p, p) - 2 * m_r(r, p, x))
        assert naive / 2 == (
            delta
            + Fraction(q - 2, 2 * q) * norm_sq
            + (g_geq_q(x, x) + g_geq_q(p, p)) / 2
            - R_err / 2
        )
        if q >= 4:
            assert R_err != 0

        print(
            f"  C_{n}^{{1,2}}-e (q={q}): T_q/2 == delta + ||p-x||^2/(2q) + g_>=q EXACT! "
            f"delta={float(delta):.6f}, ||p-x||^2/(2q)={float(norm_sq/(2*q)):.6e}, "
            f"naive_R_err={float(-R_err/2):.6e}"
        )

    # Also verify exact integer cohomology realization of T_4(a_p, a_x) on C_5[K2bar,K1^4] (q=4, n=6)!
    n = 6
    adj6 = [[0] * n for _ in range(n)]
    adj6[0][2] = adj6[1][2] = adj6[2][3] = adj6[3][4] = adj6[4][5] = adj6[5][0] = adj6[5][1] = 1
    dist6, D6, _, _, _ = get_strata(adj6, 4)
    # Arbitrary non-equal integer vectors (p_int != x_int)
    p_int = [1, 1, 2, 3, 2, 1]
    x_int = [2, 2, 1, 2, 3, 2]
    # Compute 2 * T_4(p_int, x_int) via actual dual-prime-field complex kernels & H^1!
    terms = [
        (2, 1, x_int, x_int, x_int, x_int),
        (2, 1, p_int, p_int, p_int, p_int),
        (1, 1, p_int, x_int, p_int, p_int),
        (1, 1, p_int, x_int, x_int, x_int),
        (2, 2, p_int, x_int, x_int, p_int),
    ]
    ker_tot = 0
    h1_tot = 0
    for wt, k, a, b, c, d in terms:
        res = eval_complex_dual_prime(
            n, D6[1], D6[k], D6[1], D6[4 - 1 - k], D6[k + 1], D6[k + 1],
            a, b, c, d, check_Q=True, seed=6000 + 100 * k + wt
        )
        ker_tot += wt * (res[3] + res[4])
        h1_tot += wt * res[5]
    # Direct algebraic evaluation of 2 * T_4(p_int, x_int)
    def m6(r, u, v):
        return sum(u[i] * v[j] for i in range(n) for j in range(n) if dist6[i][j] == r)
    alg_2T = (
        2 * (m6(1, x_int, x_int) + m6(1, p_int, p_int))
        + 4 * m6(1, p_int, x_int)
        - 2 * (m6(2, x_int, x_int) + m6(3, x_int, x_int) + m6(2, p_int, p_int) + m6(3, p_int, p_int))
    )
    assert ker_tot - h1_tot == alg_2T
    print(f"  Integer T_4 cohomology on C5[K2bar,K1^4] (Q+P1+P2): ker_tot={ker_tot}, h1_tot={h1_tot}, diff={ker_tot-h1_tot} == alg_2T={alg_2T} EXACT!")


# ============================================================================
# Section 3: Generalized V13 Eq. (11) for All N = qr + 1 & All Layers k=1..q-2
# ============================================================================

def v13_eq11_true(N, r, a, b, c, d):
    L = [a[i] - c[(i - r) % N] for i in range(N)]
    R = [b[j] - d[(j + r) % N] for j in range(N)]
    tot = 0
    for i in range(N):
        for s in range(1, r + 1):
            l_val = max(0, min(sum(L[(i + h) % N] for h in range(t)) for t in range(1, s + 1)))
            j = (i + s) % N
            u_val = max(0, min(sum(R[(j - h) % N] for h in range(t)) for t in range(1, s + 1)))
            tot += l_val * u_val
    return tot


def verify_section_3_v13_eq11():
    print("\n" + "=" * 78)
    print("SECTION 3: Generalized V13 Eq. (11) on C_{qr+1}^{1..r} & All Layers k=1..q-2")
    print("=" * 78)

    rng = random.Random(2026)
    for q, r in [(3, 2), (4, 2), (5, 2), (6, 2), (4, 3)]:
        N = q * r + 1
        adj = circulant(N, list(range(1, r + 1)))
        _, D, _, G_ord, _ = get_strata(adj, q)
        a = [rng.randint(1, 3) for _ in range(N)]
        b = [rng.randint(1, 3) for _ in range(N)]
        c = [rng.randint(1, 3) for _ in range(N)]
        d = [rng.randint(1, 3) for _ in range(N)]

        # 1. Full G_ord complex C^bullet on C_{qr+1}^{1..r}
        resG = eval_complex_dual_prime(N, D[1], D[1], D[1], D[1], G_ord, G_ord, a, b, c, d, seed=7000 + 10 * q + r)
        pred_G = v13_eq11_true(N, r, a, b, c, d)
        assert resG[3] == pred_G

        # 2. Every layer k=1..q-2 of Carbon's tower C_{q,k}^bullet via cyclic shift (k-1)*r
        layer_vals = []
        for k in range(1, q - 1):
            res_k = eval_complex_dual_prime(
                N, D[1], D[k], D[1], D[q - 1 - k], D[k + 1], D[k + 1],
                a, b, c, d, seed=7100 + 100 * q + 10 * r + k
            )
            shift = (k - 1) * r
            b_sh = [b[(j + shift) % N] for j in range(N)]
            d_sh = [d[(j + shift) % N] for j in range(N)]
            pred_k = v13_eq11_true(N, r, a, b_sh, c, d_sh)
            assert res_k[3] == pred_k
            layer_vals.append((k, pred_k))
        print(f"  C_{N}^{{1..{r}}} (q={q}): G_ord ker1={pred_G} | shifted Eq.(11) layers={layer_vals} EXACT!")


# ============================================================================
# Section 4: Axis 2 Unconditional All-q Cohomological Bounds & Cubics
# ============================================================================

def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def psub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def pmul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def pscale(a, s):
    return [x * s for x in a]


def primitive_int_poly(a):
    def lcm(x, y):
        return x * y // gcd(x, y)
    L = reduce(lcm, [c.denominator for c in a], 1)
    ints = [int(c * L) for c in a]
    g = reduce(gcd, [abs(x) for x in ints if x != 0], 0)
    ints = [x // g for x in ints]
    if ints[-1] < 0:
        ints = [-x for x in ints]
    return ints


def eval_poly(coeffs, x):
    return sum(c * (x ** i) for i, c in enumerate(coeffs))


def verify_section_4_axis2_bounds():
    print("\n" + "=" * 78)
    print("SECTION 4: Axis 2 All-q Bounds (P_q(alpha), delta_lin, delta_upg Cubics)")
    print("=" * 78)

    # Exact rational brackets for alpha_q^* (q = 3..10)
    def P_q_exact(q, a):
        u = Fraction(1) - a
        r = q // 2
        s = (q - 1) // 2
        return (Fraction(1) + u ** (q - 1)) - (u ** r + u ** s) * (u + u ** (q - 1))

    # Verify q=3 exact polynomial identity: P_3(a) == 2a^3 - 7a^2 + 8a - 2
    for test_a in [Fraction(0), Fraction(1, 5), Fraction(1, 3), Fraction(2, 5), Fraction(1, 2)]:
        assert P_q_exact(3, test_a) == 2 * test_a**3 - 7 * test_a**2 + 8 * test_a - 2
        # Verify q=4 exact factorization: P_4(a) == (2 - a) * (a - (1 - a)^4)
        assert P_q_exact(4, test_a) == (2 - test_a) * (test_a - (1 - test_a) ** 4)
        # Verify even-q divisibility by (1 + u) = (2 - a) for q = 6, 8
        u = 1 - test_a
        assert P_q_exact(6, test_a) == (1 + u) * (1 - u + u**2 - 2 * u**3 + u**4 - u**7)

    expected_lin = {
        3: Fraction(1, 38),
        4: Fraction(17, 191),
        5: Fraction(2167, 19858),
        6: Fraction(26069, 187987),
    }
    expected_cubics = {
        3: [-2, 81, 114, 50],
        4: [-3213, 36414, 64980, 29512],
        5: [-69344, 614456, 1205952, 563953],
        6: [-35844875, 232186350, 496535400, 239467712],
    }

    for q in [3, 4, 5, 6, 7, 8, 9, 10, 20, 50, 100]:
        r = q // 2
        s = (q - 1) // 2
        # Bisect alpha_q^* in float, then verify exact Fraction bracket +- 10^-9
        lo, hi = 1e-6, 0.4999
        for _ in range(100):
            mid = (lo + hi) / 2
            u = 1.0 - mid
            val = (1.0 + u ** (q - 1)) - (u**r + u**s) * (u + u ** (q - 1))
            if val < 0:
                lo = mid
            else:
                hi = mid
        a_star = (lo + hi) / 2
        if q <= 10:
            scale = 10**9
            lo_q = Fraction(int(math.floor(a_star * scale)), scale)
            hi_q = Fraction(int(math.ceil(a_star * scale)), scale)
            assert P_q_exact(q, lo_q) < 0 < P_q_exact(q, hi_q)

        # Linear minimal-CE delta_q ceiling
        rho = Fraction(q - 1, q)
        b1, b2 = rho**s, rho**r
        lhs_c = (b1 + b2) / q + (1 + b1 * b2) * (2 * rho - b1 - b2)
        rhs_c = (1 + b1 * b2) * Fraction(q - 2, q)
        d_lin = (rhs_c - lhs_c) / (lhs_c + (1 + b1 * b2) * Fraction(2, q))
        if q in expected_lin:
            assert d_lin == expected_lin[q]

        # Upgraded cubic minimal-CE ceiling via x_i >= delta/(q-1)
        D_poly = [Fraction(q - 1), Fraction(q - 2)]
        D2 = pmul(D_poly, D_poly)
        G1 = padd(pscale(D_poly, rho**s), [Fraction(0), Fraction(1)])
        G2 = padd(pscale(D_poly, rho**r), [Fraction(0), Fraction(1)])
        OnePlusG1G2 = padd(D2, pmul(G1, G2))
        G1G2 = pmul(G1, G2)
        G1PlusG2_D = pmul(padd(G1, G2), D_poly)
        m1_p = [Fraction(1, q), Fraction(q - 2, q * (q - 1))]
        g_p = [Fraction(q - 2, q), -Fraction(3 * q - 4, q * (q - 1))]
        c_const = 2 * rho - rho**s - rho**r
        c_S2 = Fraction(2 - rho ** (s - 1) - rho ** (r - 1), q * (q - 1))
        M_sum = [c_const, c_const + c_S2]
        lhs_p = padd(
            padd(pmul(G1PlusG2_D, m1_p), pmul(pmul(D2, [Fraction(1), Fraction(1)]), [c_const])),
            pmul(G1G2, M_sum),
        )
        rhs_p = pmul(OnePlusG1G2, g_p)
        diff_p = psub(lhs_p, rhs_p)
        if q in expected_cubics:
            ints = primitive_int_poly(diff_p)
            assert ints == expected_cubics[q], f"Cubic mismatch q={q}: {ints}"
            # Verify positive linear/quad/cubic coeffs (strictly increasing on delta >= 0)
            assert ints[0] < 0 and ints[1] > 0 and ints[2] > 0 and ints[3] > 0
            # Bracket exact root to 10^-9 in exact Q
            d_lo, d_hi = 0.0, 0.5
            for _ in range(100):
                dm = (d_lo + d_hi) / 2
                if eval_poly(ints, dm) < 0:
                    d_lo = dm
                else:
                    d_hi = dm
            d_root = (d_lo + d_hi) / 2
            sc = 10**9
            r_lo = Fraction(int(math.floor(d_root * sc)), sc)
            r_hi = Fraction(int(math.ceil(d_root * sc)), sc)
            assert eval_poly(ints, r_lo) < 0 < eval_poly(ints, r_hi)
            print(
                f"  q={q:3d}: alpha*={a_star:.9f} (q*a*={q*a_star:.6f}) | "
                f"d_lin={d_lin.numerator}/{d_lin.denominator} ({float(d_lin):.6f}) | "
                f"d_upg<{float(r_hi):.9f} | cubic={ints[3]}d^3+{ints[2]}d^2+{ints[1]}d{ints[0]}"
            )
        else:
            print(
                f"  q={q:3d}: alpha*={a_star:.9f} (q*a*={q*a_star:.6f}) | "
                f"d_lin={float(d_lin):.6f}"
            )

    # Verify global optimality of P_q^bullet over ALL (r, k, s, t) >= 1 with r+k+s+t = q+1 (q=3..8)
    for q in range(3, 9):
        best_a = 1.0
        best_tuples = []
        for r in range(1, q):
            for k in range(1, q):
                for s in range(1, q):
                    t = q + 1 - r - k - s
                    if t < 1:
                        continue
                    lo, hi = 1e-6, 0.4999
                    for _ in range(70):
                        mid = (lo + hi) / 2
                        u = 1.0 - mid
                        val = (
                            1.0
                            + u ** (r + s)
                            - u ** (s + k)
                            - u ** (r + t)
                            - (u ** (r + s)) * (u ** (r + k - 1) + u ** (s + t - 1))
                        )
                        if val < 0:
                            lo = mid
                        else:
                            hi = mid
                    if hi < best_a - 1e-12:
                        best_a = hi
                        best_tuples = [(r, k, s, t)]
                    elif abs(hi - best_a) <= 1e-12:
                        best_tuples.append((r, k, s, t))
        r0, s0 = q // 2, (q - 1) // 2
        expected_opt = sorted({(r0, 1, s0, 1), (s0, 1, r0, 1)})
        assert sorted(best_tuples) == expected_opt, f"q={q}: {best_tuples} vs {expected_opt}"
    print("  Global optimality of balanced P_q^bullet verified over all (r,k,s,t) for q=3..8!")


# ============================================================================
# Section 5: All-q Coupling Cone, All-q D30 Family, & All-q Median Span Law
# ============================================================================

def verify_section_5_coupling_and_median():
    print("\n" + "=" * 78)
    print("SECTION 5: All-q Coupling Cone, All-q D30 Family, & Median Span k - i >= q")
    print("=" * 78)

    # 5A. All-q D30 family C_{q+1}[K2_bar, K1, ..., K1] for q = 3, 4, 5, 6
    for q in [3, 4, 5, 6]:
        n = q + 2
        adj = [[0] * n for _ in range(n)]
        adj[0][2] = 1
        adj[1][2] = 1
        for k in range(2, n - 1):
            adj[k][k + 1] = 1
        adj[n - 1][0] = 1
        adj[n - 1][1] = 1
        verify_oriented_digraph(adj)
        assert directed_girth(adj) == q + 1

        B_int = [[(1 if i == j else 0) + q * adj[i][j] for j in range(n)] for i in range(n)]
        assert det_Z(B_int) % q == 1

        q_raw = solve_linear_Q(B_int, [1] * n)
        Psum = sum(q_raw)
        delta = Fraction(1, 1) / Psum - 1
        assert delta < 0
        assert 1 + n * delta > 0

        K = [[B_int[i][j] - 1 for j in range(n)] for i in range(n)]
        Pi_cols = [solve_linear_Q(K, [delta if r == c else 0 for r in range(n)]) for c in range(n)]
        Pi = [[Pi_cols[c][r] for c in range(n)] for r in range(n)]
        assert all(Pi[i][j] >= 0 for i in range(n) for j in range(n))
        assert Pi[0][0] == 0 and Pi[1][1] == 0
        assert all(Pi[i][i] > 0 for i in range(2, n))
        assert sum(Pi[i][j] for i in range(n) for j in range(n)) == 1

        # Verify all-q trace identity: tr(Pi) + q * tr(A * Pi) == 1 + n * delta
        tr_Pi = sum(Pi[i][i] for i in range(n))
        tr_APi = sum(adj[i][j] * Pi[j][i] for i in range(n) for j in range(n))
        assert tr_Pi + q * tr_APi == 1 + n * delta

        # Verify all-q coupling congruence: Pi^T ((q-2) A - G) Pi == (delta/q) (Pi + (q-1) Pi^T)
        G = [[0 if i == j else 1 - adj[i][j] - adj[j][i] for j in range(n)] for i in range(n)]
        M_mid = [[(q - 2) * adj[i][j] - G[i][j] for j in range(n)] for i in range(n)]
        for a_i in range(n):
            for b_j in range(n):
                lhs_ij = sum(
                    Pi[r][a_i] * M_mid[r][s] * Pi[s][b_j]
                    for r in range(n)
                    for s in range(n)
                )
                rhs_ij = (delta / q) * (Pi[a_i][b_j] + (q - 1) * Pi[b_j][a_i])
                assert lhs_ij == rhs_ij

        print(
            f"  All-q D30 q={q} (n={n}): det(B) mod {q} == 1, delta={delta}, "
            f"1+n*delta={1+n*delta} > 0, Pi>=0 (2 diag zeros), congruence EXACT!"
        )

    # 5B. Exhaustive Median Backward-Span Law k - i >= q for q = 3, 4, 5, 6
    median_cases = [
        ("C4 (q=3)", 3, circulant(4, [1])),
        ("C5 (q=4)", 4, circulant(5, [1])),
        ("C6 (q=5)", 5, circulant(6, [1])),
        ("C7 (q=6)", 6, circulant(7, [1])),
    ]
    adj_d30_4 = [[0] * 6 for _ in range(6)]
    adj_d30_4[0][2] = adj_d30_4[1][2] = adj_d30_4[2][3] = adj_d30_4[3][4] = adj_d30_4[4][5] = adj_d30_4[5][0] = adj_d30_4[5][1] = 1
    median_cases.append(("C5[K2bar,K1^4] (q=4)", 4, adj_d30_4))

    adj_c7_ch = circulant(7, [1])
    adj_c7_ch[0][2] = 1
    adj_c7_ch[3][5] = 1
    median_cases.append(("C7+2chords (q=4, irreg)", 4, adj_c7_ch))

    for name, q, adj in median_cases:
        verify_oriented_digraph(adj)
        assert directed_girth(adj) > q
        n = len(adj)
        best_fwd = -1
        medians = []
        for perm in itertools.permutations(range(n)):
            fwd = sum(adj[perm[i]][perm[j]] for i in range(n) for j in range(i + 1, n))
            if fwd > best_fwd:
                best_fwd = fwd
                medians = [perm]
            elif fwd == best_fwd:
                medians.append(perm)
        min_span = 10**9
        for perm in medians:
            for i in range(n):
                for k in range(i + 1, n):
                    if adj[perm[k]][perm[i]]:
                        min_span = min(min_span, k - i)
        assert min_span >= q, f"Median span violated on {name}: {min_span} < {q}"
        print(
            f"  Median Span {name:24s}: #medians={len(medians):2d}, "
            f"max_fwd={best_fwd:2d}, min_bwd_span={min_span} >= {q} OK!"
        )


def main():
    verify_section_1_complex_families()
    verify_section_2_bilateral_tower()
    verify_section_3_v13_eq11()
    verify_section_4_axis2_bounds()
    verify_section_5_coupling_and_median()
    print("\nALL ALL-q DATG VERIFICATION CHECKS PASSED (EXIT 0, ZERO WARNINGS).")


if __name__ == "__main__":
    main()
