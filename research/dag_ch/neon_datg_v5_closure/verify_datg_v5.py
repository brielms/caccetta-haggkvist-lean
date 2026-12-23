#!/usr/bin/env python3
"""
Exact standalone verification suite for DATG v5:
  research/dag_ch/neon_datg_v5_closure/report.md

Run from repository root:
  python -B -W error research/dag_ch/neon_datg_v5_closure/verify_datg_v5.py

Zero external file I/O, zero float-only proofs for exact theorems.
All rational identities use exact fractions.Fraction; all matrix/operator ranks
are verified identically over TWO independent large prime fields:
  F_{1000000007} and F_{1000000009}.
"""

from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations
from random import Random
import numpy as np

PRIMES = (1_000_000_007, 1_000_000_009)


# ---------------------------------------------------------------------------
# Self-Contained Exact Graph Builders & Benchmarks
# ---------------------------------------------------------------------------
def from_bitrows(rows):
    n = len(rows)
    A = np.zeros((n, n), dtype=np.int8)
    for i, s in enumerate(rows):
        for j, ch in enumerate(s):
            if ch == "1":
                A[i, j] = 1
    return A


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


def build_disc6():
    A = np.zeros((6, 6), dtype=np.int8)
    for u, v in [(0, 2), (1, 0), (1, 4), (1, 5), (2, 3), (3, 1), (3, 4), (4, 0), (5, 0), (5, 2), (5, 4)]:
        A[u, v] = 1
    return A


def build_multi_twisted(H, twisted_pairs, sizes_per_pair):
    """Replace each disjoint adjacent pair (u, v) in H (with O_H(u) cap I_H(v) = empty)
    by two independent sets of size r with backward matching v_i -> u_i and forward
    complement u_j -> v_i (j != i)."""
    k = H.shape[0]
    s = [1] * k
    for (u, v), r in zip(twisted_pairs, sizes_per_pair):
        s[u] = r
        s[v] = r
    blocks = [np.zeros((s[i], s[i]), dtype=np.int8) for i in range(k)]
    A = lex_sub(H, blocks)
    offs = [0]
    for sz in s:
        offs.append(offs[-1] + sz)
    for (u, v), r in zip(twisted_pairs, sizes_per_pair):
        ou, ov = offs[u], offs[v]
        A[ou:ou + r, ov:ov + r] = 0
        A[ov:ov + r, ou:ou + r] = 0
        for i in range(r):
            for j in range(r):
                if i == j:
                    A[ov + i, ou + j] = 1
                else:
                    A[ou + j, ov + i] = 1
    return A, offs, s


def exact_quotient_M_twisted(H, twisted_pairs, sizes_per_pair):
    k = H.shape[0]
    s = [1] * k
    for (u, v), r in zip(twisted_pairs, sizes_per_pair):
        s[u] = r
        s[v] = r
    M = [[Q(0)] * k for _ in range(k)]
    for i in range(k):
        M[i][i] = Q(1, s[i])
        for j in range(k):
            if H[i, j]:
                M[i][j] = Q(3)
    for (u, v), r in zip(twisted_pairs, sizes_per_pair):
        M[u][v] = Q(3 * (r - 1), r)
        M[v][u] = Q(3, r)
    return M, s


PRIME_ROWS = {
    "prime_0": (
        "000000110010", "001100001001", "100000001010", "001011001001",
        "100001010010", "101000010010", "010100000100", "010000100100",
        "100010000010", "010100000001", "000000110100", "101011001000",
    ),
    "prime_1": (
        "000000110", "001110000", "100000001", "001011001", "100001000",
        "101000010", "010100000", "010000100", "100010010",
    ),
    "prime_2": (
        "0010100011", "0011000100", "0001110000", "0000010100", "0001011001",
        "0000001100", "0100000100", "1000000000", "0111011000", "0101011010",
    ),
    "prime_3": (
        "000000001111", "000001010001", "000010110000", "000001110000",
        "000100110000", "001000010000", "010000010000", "100000000000",
        "011111100001", "011111101000", "001111100100", "001111000010",
    ),
    "prime_4": (
        "01101000", "00110000", "00011100", "00000101",
        "00010110", "00000011", "01000001", "10000000",
    ),
    "prime_5": (
        "0101000100", "0011100000", "0001100010", "0000110000", "0000010010",
        "0000001101", "1110000000", "0110000001", "1000010001", "0100001000",
    ),
    "prime_6": (
        "00010011", "00110100", "10010000", "00001000",
        "00000101", "10100000", "01010000", "01000010",
    ),
    "S1_top0_n11": (
        "01110000000", "00111100000", "00011010000", "00001111000",
        "00000111100", "00000011101", "00000001110", "00000000111",
        "10000000011", "11000000000", "10100000010",
    ),
}

K1 = np.zeros((1, 1), dtype=np.int8)
C3 = circulant(3, [1])
C4 = circulant(4, [1])
C7 = circulant(7, [1, 2])
C8 = circulant(8, [1, 3])
C10 = circulant(10, [1, 2, 3])
D15 = circulant(15, [1, 2, 4, 8])
SAT14 = lex_sub(C4, [K1, C4, K1, C8])
BLK_SAT24 = lex_sub(C4, [C4, C8, C8, C4])
C7_2XC8 = lex_sub(C7, [K1, K1, C8, C8, K1, K1, K1])


# ---------------------------------------------------------------------------
# Exact Graph Predicates, Rational Linear Algebra, Dinic DM Core, & F_p Rank
# ---------------------------------------------------------------------------
def gap_matrix(A):
    n = A.shape[0]
    G = (1 - A - A.T).astype(np.int8)
    np.fill_diagonal(G, 0)
    return G


def is_c3_free(A):
    if np.any(np.diag(A) != 0) or np.any((A & A.T) != 0):
        return False
    A2 = (A.astype(np.int32) @ A.astype(np.int32)) > 0
    return not bool(np.any(A2 & (A.T > 0)))


def is_saturated(A):
    if not is_c3_free(A):
        return False
    G = gap_matrix(A)
    A2 = (A.astype(np.int32) @ A.astype(np.int32)) > 0
    return bool(np.all((G == 0) | A2))


def is_strongly_connected(A):
    n = A.shape[0]
    for s in range(n):
        vis = {s}
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if A[u, v] and v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) < n:
            return False
    return True


def is_c4_covered(A):
    n = A.shape[0]
    A2 = (A.astype(np.int32) @ A.astype(np.int32)) > 0
    # Arc (u, v) lies on a directed C_4 iff exists w with v -> w and (w, u) in A^2!
    for u in range(n):
        for v in range(n):
            if A[u, v]:
                if not np.any((A[v] > 0) & A2[:, u]):
                    return False
    return True


def is_prime_digraph(A):
    n = A.shape[0]
    if n <= 3:
        return True
    out_m = [0] * n
    in_m = [0] * n
    for i in range(n):
        for j in range(n):
            if A[i, j]:
                out_m[i] |= 1 << j
                in_m[j] |= 1 << i
    full = (1 << n) - 1
    for u in range(n):
        for v in range(u + 1, n):
            mm = (1 << u) | (1 << v)
            q = [v]
            ou, iu = out_m[u], in_m[u]
            while q:
                x = q.pop()
                diff = ((ou ^ out_m[x]) | (iu ^ in_m[x])) & (~mm) & full
                while diff:
                    lsb = diff & -diff
                    w = lsb.bit_length() - 1
                    mm |= lsb
                    q.append(w)
                    diff ^= lsb
                if mm == full:
                    break
            if mm != full:
                return False
    return True


def has_no_domination(A):
    n = A.shape[0]
    for i in range(n):
        for j in range(n):
            if i != j:
                if np.all(A[i] <= A[j]) or np.all(A[:, i] <= A[:, j]):
                    return False
    return True


def gap_components(A):
    n = A.shape[0]
    G = gap_matrix(A)
    vis = [False] * n
    comps = 0
    for i in range(n):
        if not vis[i]:
            comps += 1
            st = [i]
            vis[i] = True
            while st:
                u = st.pop()
                for v in range(n):
                    if G[u, v] and not vis[v]:
                        vis[v] = True
                        st.append(v)
    return comps


def solve_linear_exact(M, rhs):
    n = len(M)
    Aug = [[Q(M[i][j]) for j in range(n)] + [Q(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if Aug[r][col] != 0), None)
        if piv is None:
            return None
        Aug[col], Aug[piv] = Aug[piv], Aug[col]
        pv = Aug[col][col]
        Aug[col] = [v / pv for v in Aug[col]]
        for r in range(n):
            if r != col and Aug[r][col] != 0:
                f = Aug[r][col]
                Aug[r] = [Aug[r][c] - f * Aug[col][c] for c in range(n + 1)]
    return [Aug[i][n] for i in range(n)]


def exact_equalizers(A, diag_vals=None):
    n = A.shape[0]
    if diag_vals is None:
        diag_vals = [Q(1)] * n
    M = [[(diag_vals[i] if i == j else Q(0)) + Q(3 * int(A[i, j])) for j in range(n)] for i in range(n)]
    MT = [[M[j][i] for j in range(n)] for i in range(n)]
    vx = solve_linear_exact(M, [Q(1)] * n)
    vp = solve_linear_exact(MT, [Q(1)] * n)
    assert vx is not None and vp is not None
    assert all(v > 0 for v in vx) and all(v > 0 for v in vp)
    sx, sp = sum(vx, Q(0)), sum(vp, Q(0))
    assert sx == sp
    x = [v / sx for v in vx]
    p = [v / sp for v in vp]
    delta = Q(1) / sx - Q(1)
    B_quad = sum(((p[i] - x[i]) ** 2 for i in range(n)), Q(0)) / Q(6)
    return x, p, delta, B_quad, M


def solve_quotient_exact(M, s):
    k = len(M)
    MT = [[M[j][i] for j in range(k)] for i in range(k)]
    vx = solve_linear_exact(M, [Q(1)] * k)
    vp = solve_linear_exact(MT, [Q(1)] * k)
    assert vx is not None and vp is not None
    assert all(v > 0 for v in vx) and all(v > 0 for v in vp)
    sx, sp = sum(vx, Q(0)), sum(vp, Q(0))
    assert sx == sp
    X = [v / sx for v in vx]
    P = [v / sp for v in vp]
    delta = Q(1) / sx - Q(1)
    B_vtx = sum(((P[a] - X[a]) ** 2) / Q(6 * s[a]) for a in range(k))
    B_blk = sum(((P[a] - X[a]) ** 2) / Q(6) for a in range(k))
    return X, P, delta, B_vtx, B_blk


def exact_pi_matrix(M, delta):
    n = len(M)
    K = [[M[i][j] - Q(1) for j in range(n)] for i in range(n)]
    cols = [solve_linear_exact(K, [Q(1 if i == k else 0) for i in range(n)]) for k in range(n)]
    return [[delta * cols[j][i] for j in range(n)] for i in range(n)]


def dinic_mincut_reach_exact(num_nodes, s, t, edges_cap):
    zero = Q(0)
    inf_val = sum((c for _, _, c in edges_cap), zero) + Q(1)
    adj = [[] for _ in range(num_nodes)]
    for u, v, c in edges_cap:
        adj[u].append([v, c, len(adj[v])])
        adj[v].append([u, zero, len(adj[u]) - 1])
    while True:
        level = [-1] * num_nodes
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > zero and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        it = [0] * num_nodes

        def dfs(u, pushed):
            if u == t or pushed <= zero:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, cap, rev = e
                if cap > zero and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > zero:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return zero

        while dfs(s, inf_val) > zero:
            pass

    vis = [False] * num_nodes
    vis[s] = True
    q = deque([s])
    while q:
        u = q.popleft()
        for v, cap, _ in adj[u]:
            if cap > zero and not vis[v]:
                vis[v] = True
                q.append(v)
    return vis


def dm_core_exact(A, a_Q, b_Q):
    n = A.shape[0]
    G = gap_matrix(A)
    C = A.copy()
    inf_val = (sum(a_Q, Q(0)) + sum(b_Q, Q(0))) * 100 + Q(1)
    for _ in range(n * n + 2):
        C_out = np.zeros_like(C)
        for i in range(n):
            ci = [int(u) for u in np.flatnonzero(C[i])]
            if not ci:
                continue
            gi = [int(w) for w in np.flatnonzero(G[i])]
            if not gi:
                for u in ci:
                    C_out[i, u] = 1
                continue
            nc, ng = len(ci), len(gi)
            s, t = 0, 1 + nc + ng
            edges = [(s, 1 + iu, b_Q[u]) for iu, u in enumerate(ci)]
            edges += [(1 + nc + iw, t, a_Q[w]) for iw, w in enumerate(gi)]
            edges += [(1 + iu, 1 + nc + iw, inf_val) for iu, u in enumerate(ci) for iw, w in enumerate(gi) if A[u, w]]
            vis = dinic_mincut_reach_exact(t + 1, s, t, edges)
            for iu, u in enumerate(ci):
                if vis[1 + iu]:
                    C_out[i, u] = 1
        C_in = np.zeros_like(C)
        for j in range(n):
            cj = [int(u) for u in np.flatnonzero(C[:, j])]
            if not cj:
                continue
            gj = [int(w) for w in np.flatnonzero(G[j])]
            if not gj:
                for u in cj:
                    C_in[u, j] = 1
                continue
            nc, ng = len(cj), len(gj)
            s, t = 0, 1 + nc + ng
            edges = [(s, 1 + iu, a_Q[u]) for iu, u in enumerate(cj)]
            edges += [(1 + nc + iw, t, b_Q[w]) for iw, w in enumerate(gj)]
            edges += [(1 + iu, 1 + nc + iw, inf_val) for iu, u in enumerate(cj) for iw, w in enumerate(gj) if A[w, u]]
            vis = dinic_mincut_reach_exact(t + 1, s, t, edges)
            for iu, u in enumerate(cj):
                if vis[1 + iu]:
                    C_in[u, j] = 1
        C_next = C_out & C_in
        if np.array_equal(C_next, C):
            break
        C = C_next
    return C


def is_matching(C):
    return bool(np.all(C.sum(axis=1) <= 1) and np.all(C.sum(axis=0) <= 1))


def matching_kernel_exact(A, C, a_Q, b_Q):
    n = A.shape[0]
    G = gap_matrix(A)
    total = Q(0)
    for i, j in zip(*np.nonzero(C)):
        i, j = int(i), int(j)
        s_in = a_Q[i] - sum((b_Q[w] for w in range(n) if G[j, w] and A[w, i]), Q(0))
        s_out = b_Q[j] - sum((a_Q[w] for w in range(n) if G[i, w] and A[j, w]), Q(0))
        if s_in > 0 and s_out > 0:
            total += s_in * s_out
    return total


def mod_rank(M_np, mod):
    M = M_np.astype(np.int64) % mod
    nrows, ncols = M.shape
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        nz = np.flatnonzero(M[r:, c])
        if len(nz) == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv_p = pow(int(M[r, c]), mod - 2, mod)
        M[r, c:] = (M[r, c:] * inv_p) % mod
        if r + 1 < nrows:
            factors = M[r + 1:, c]
            nz_rows = np.flatnonzero(factors)
            if len(nz_rows) > 0:
                idx = r + 1 + nz_rows
                M[idx, c:] = (M[idx, c:] - (factors[nz_rows, None] * M[r, c:]) % mod) % mod
        r += 1
    return r


def mod_nullspace(M_np, mod):
    M = M_np.astype(np.int64) % mod
    nrows, ncols = M.shape
    piv_cols = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        nz = np.flatnonzero(M[r:, c])
        if len(nz) == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv_p = pow(int(M[r, c]), mod - 2, mod)
        M[r, c:] = (M[r, c:] * inv_p) % mod
        factors = M[:, c].copy()
        factors[r] = 0
        nz_rows = np.flatnonzero(factors)
        if len(nz_rows) > 0:
            M[nz_rows, c:] = (M[nz_rows, c:] - (factors[nz_rows, None] * M[r, c:]) % mod) % mod
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = np.zeros((len(free_cols), ncols), dtype=np.int64)
    for bi, fc in enumerate(free_cols):
        basis[bi, fc] = 1
        for ri, pc in enumerate(piv_cols):
            if M[ri, fc] != 0:
                basis[bi, pc] = (mod - M[ri, fc]) % mod
    return basis


def matmul_mod(X, Y, mod):
    n = X.shape[0]
    res = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for k in range(n):
            xik = int(X[i, k])
            if xik:
                for j in range(n):
                    ykj = int(Y[k, j])
                    if ykj:
                        res[i, j] = (int(res[i, j]) + xik * ykj) % mod
    return res


def solve_mod_system(M_mat, rhs_vec, mod):
    nr, nc = M_mat.shape
    Aug = np.hstack([M_mat % mod, (rhs_vec % mod).reshape(-1, 1)])
    pivs = []
    r = 0
    for c in range(nc):
        if r >= nr:
            break
        nz = np.flatnonzero(Aug[r:, c])
        if len(nz) == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            Aug[[r, piv]] = Aug[[piv, r]]
        inv_p = pow(int(Aug[r, c]), mod - 2, mod)
        Aug[r, c:] = (Aug[r, c:] * inv_p) % mod
        f = Aug[:, c].copy()
        f[r] = 0
        nzr = np.flatnonzero(f)
        if len(nzr):
            Aug[nzr, c:] = (Aug[nzr, c:] - (f[nzr, None] * Aug[r, c:]) % mod) % mod
        pivs.append((r, c))
        r += 1
    for rr in range(r, nr):
        if Aug[rr, nc] != 0:
            return None
    y = np.zeros(nc, dtype=np.int64)
    for rr, cc in pivs:
        y[cc] = Aug[rr, nc]
    return y


# ---------------------------------------------------------------------------
# SECTION 1 (AXIS v5-1): Barrier v5-A (Prime Centroid Disproof + Unbounded k/B)
#                        & Theorem v5-A1 (Exact 1-Arc Disjoint Linear-Form Bound)
# ---------------------------------------------------------------------------
def verify_section1_axis1_prime_disproof_and_1arc_bound():
    print("=" * 78)
    print("SECTION 1 (AXIS v5-1): PRIME SATURATED SatD=1 DISPROOF & 1-ARC LINEAR-FORM BOUND")
    print("=" * 78)

    # 1a. Smallest exact prime saturated SatD=1 witness: C7_2pair_sep(r=3), n=15!
    A15, offs15, s15 = build_multi_twisted(C7, [(0, 1), (3, 4)], [3, 3])
    assert A15.shape == (15, 15) and int(A15.sum()) == 58 and int(gap_matrix(A15).sum()) == 94
    assert is_c3_free(A15) and is_saturated(A15) and is_prime_digraph(A15)
    assert is_strongly_connected(A15) and is_c4_covered(A15) and has_no_domination(A15)
    assert gap_components(A15) == 1
    x15, p15, d15, B15, _ = exact_equalizers(A15)
    assert d15 == Q(-8605, 123567)
    assert B15 == Q(13576216, 5089601163)
    C15 = dm_core_exact(A15, p15, x15)
    core15 = [(int(i), int(j)) for i, j in zip(*np.nonzero(C15))]
    assert core15 == [(13, 14)] and is_matching(C15)
    k15 = matching_kernel_exact(A15, C15, p15, x15)
    assert k15 == Q(69139225, 15268803489)
    assert k15 / B15 == Q(69139225, 40728648) and k15 > B15

    # Verify 1-arc hGapExpand holds on EVERY arc of C7_2pair_sep(r=3), AND verify Theorem v5-A1!
    G15 = gap_matrix(A15)
    for i in range(15):
        for j in range(15):
            if A15[i, j]:
                o_set = {w for w in range(15) if G15[i, w] and A15[j, w]}
                i_set = {w for w in range(15) if G15[j, w] and A15[w, i]}
                # Pairwise disjointness of {i}, {j}, i_set, o_set
                assert i != j and i not in i_set and j not in i_set and i not in o_set and j not in o_set
                assert len(i_set & o_set) == 0
                # 1-arc hGapExpand
                assert sum((x15[w] for w in o_set), Q(0)) >= Q(2, 3) * x15[j] + Q(1, 3) * x15[i]
                assert sum((p15[w] for w in i_set), Q(0)) >= Q(2, 3) * p15[i] + Q(1, 3) * p15[j]
                # Theorem v5-A1 linear-form bound in Delta = p - x
                s_in = p15[i] - sum((x15[w] for w in i_set), Q(0))
                s_out = x15[j] - sum((p15[w] for w in o_set), Q(0))
                Delta = [p15[r] - x15[r] for r in range(15)]
                lin_ub = (Delta[i] - Delta[j]) / Q(3) + sum((Delta[u] for u in i_set), Q(0)) - sum((Delta[w] for w in o_set), Q(0))
                assert s_in + s_out <= lin_ub
                if s_in > 0 and s_out > 0:
                    assert s_in * s_out <= (lin_ub ** 2) / Q(4)

    # 1b. Prime SatD=1 Pi_blk > 0 witness: C7_1pair(r=30), n=65 (exact 2-star core)!
    A65, _, _ = build_multi_twisted(C7, [(2, 3)], [30])
    assert A65.shape == (65, 65) and int(A65.sum()) == 1087 and int(gap_matrix(A65).sum()) == 1986
    assert is_c3_free(A65) and is_saturated(A65) and is_prime_digraph(A65) and gap_components(A65) == 1
    M_c7_30, s_c7_30 = exact_quotient_M_twisted(C7, [(2, 3)], [30])
    X30, P30, d30, Bv30, _ = solve_quotient_exact(M_c7_30, s_c7_30)
    Pi30 = exact_pi_matrix(M_c7_30, d30)
    assert min(Pi30[i][j] for i in range(7) for j in range(7)) > 0
    k30 = (P30[1] - X30[6]) * (X30[2] - P30[4]) + (P30[3] - X30[1]) * (X30[4] - P30[6])
    assert k30 > Bv30
    # Verify exact vertex-level predicates on smaller member C7_1pair(r=7, n=19) where 2-star core first appears!
    A19, _, _ = build_multi_twisted(C7, [(2, 3)], [7])
    assert is_c3_free(A19) and is_saturated(A19) and is_prime_digraph(A19)
    assert is_strongly_connected(A19) and is_c4_covered(A19) and has_no_domination(A19) and gap_components(A19) == 1
    x19, p19, _, _, _ = exact_equalizers(A19)
    C19 = dm_core_exact(A19, p19, x19)
    assert int(C19.sum()) == 14

    # 1c. Unbounded prime saturated SatD=1 family: C10_5pair((1,2,2,1,1)*s), n=14*s!
    pairs10 = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]
    ratios = (1, 2, 2, 1, 1)
    prev_rat = Q(0)
    for sc in (2, 3, 4, 10, 50, 100):
        szs = [sc * c for c in ratios]
        M10, s10 = exact_quotient_M_twisted(C10, pairs10, szs)
        X10, P10, d10, Bv10, _ = solve_quotient_exact(M10, s10)
        k34 = (P10[3] - X10[0]) * (X10[4] - P10[7])
        rat = k34 / Bv10
        assert rat > prev_rat
        prev_rat = rat
        if sc == 4:
            # Verify FULL n=56 vertex graph: prime, sat, SC, C4c, noDom, SatD=1, exact DM core = B3 -> B4 (64 arcs)
            A56, _, _ = build_multi_twisted(C10, pairs10, szs)
            assert A56.shape == (56, 56)
            assert is_c3_free(A56) and is_saturated(A56) and is_prime_digraph(A56)
            assert is_strongly_connected(A56) and is_c4_covered(A56) and has_no_domination(A56)
            assert gap_components(A56) == 1
            blk_of, xv, pv = [], [], []
            for bi in range(10):
                blk_of.extend([bi] * s10[bi])
                xv.extend([X10[bi] / Q(s10[bi])] * s10[bi])
                pv.extend([P10[bi] / Q(s10[bi])] * s10[bi])
            for i in range(56):
                assert xv[i] + 3 * sum((xv[j] for j in range(56) if A56[i, j]), Q(0)) == Q(1) + d10
                assert pv[i] + 3 * sum((pv[j] for j in range(56) if A56[j, i]), Q(0)) == Q(1) + d10
            C56 = dm_core_exact(A56, pv, xv)
            bc = Counter((blk_of[int(i)], blk_of[int(j)]) for i, j in zip(*np.nonzero(C56)))
            assert bc == {(3, 4): 64}
            assert rat > 1
        if sc == 100:
            assert rat > Q(25, 1)

    print(f"  [PASS] Barrier v5-A witness C7_2pair_sep(r=3) (n=15, prime, sat, SC, C4c, noDom, SatD=1,")
    print(f"         1-arc hGapExpand everywhere): exact 1-arc core [(13,14)], k/B = {k15/B15} ({float(k15/B15):.6f} > 1).")
    print(f"  [PASS] Prime Pi_blk > 0 witness C7_1pair(r=30) (n=65): exact 2-star k/B_vtx = {float(k30/Bv30):.6f} > 1.")
    print(f"  [PASS] Unbounded prime family C10_5pair((1,2,2,1,1)*s): verified full vertex n=56 (k/B={float(prev_rat):.4f} at s=100, Theta(n) -> inf).")
    print(f"  [PASS] Theorem v5-A1 (disjoint 1-arc linear-form bound in Delta=p-x) verified on all 58 arcs of C7_2pair_sep(3).")


# ---------------------------------------------------------------------------
# SECTION 2 (AXIS v5-2): Theorem v5-B1 (0.3427018939, delta < 1/38, Pi-Cone Bounds),
#                        Theorem v5-B2 (Universal C_4 Corner-Zero), & Barrier v5-B
# ---------------------------------------------------------------------------
def verify_section2_axis2_4vec_and_pi_cone():
    print("\n" + "=" * 78)
    print("SECTION 2 (AXIS v5-2): 4-VECTOR GAP COMPLEX BOUNDS & BILATERAL Pi-CONE LAWS")
    print("=" * 78)

    # 2a. Exact rational bracketing of cubic 2*a^3 - 7*a^2 + 8*a - 2 = 0 (and 2*d^3 - 15*d^2 + 36*d - 1 = 0)
    def poly_a(a):
        return 2 * a**3 - 7 * a**2 + 8 * a - 2

    def poly_d(d):
        return 2 * d**3 - 15 * d**2 + 36 * d - 1

    a_lo, a_hi = Q(342701893, 10**9), Q(342701894, 10**9)
    assert poly_a(a_lo) < 0 < poly_a(a_hi)
    d_lo, d_hi = Q(28105681, 10**9), Q(28105682, 10**9)
    assert poly_d(d_lo) < 0 < poly_d(d_hi)
    # Check exact algebraic equivalence 27*(2*a^3 - 7*a^2 + 8*a - 2) == 2*d^3 - 15*d^2 + 36*d - 1 for d = 3*a - 1
    for a_test in [Q(1, 3), Q(17, 50), Q(7, 20), Q(2, 5)]:
        assert 27 * poly_a(a_test) == poly_d(3 * a_test - 1)

    # 2b. Verify exact 4-vector Pi-corner Euler-characteristic identities over Q on prime_4 & C_3 violation!
    P4 = from_bitrows(PRIME_ROWS["prime_4"])
    x4, p4, d4, _, M4 = exact_equalizers(P4)
    Pi4 = exact_pi_matrix(M4, d4)
    G4 = gap_matrix(P4)
    for alpha in (Q(2, 3), Q(1, 2), Q(3, 5)):
        for k, l in ((0, 0), (1, 3), (2, 5)):
            u = [Pi4[r][k] / p4[k] for r in range(8)]
            v = [Pi4[r][l] / p4[l] for r in range(8)]
            a, b, c, d = u, [alpha * z for z in v], [alpha * z for z in u], v
            chi = (
                sum(a[i] * int(P4[i, j]) * b[j] for i in range(8) for j in range(8))
                + sum(d[i] * int(P4[i, j]) * c[j] for i in range(8) for j in range(8))
                - sum(a[i] * int(G4[i, j]) * d[j] for i in range(8) for j in range(8))
                - sum(b[i] * int(G4[i, j]) * c[j] for i in range(8) for j in range(8))
            )
            ip = sum(u[r] * v[r] for r in range(8))
            pi_sym = (Pi4[l][k] + Pi4[k][l]) / (p4[k] * p4[l])
            rhs = (-(1 - alpha)**2 * (1 - ip) + (1 + alpha + alpha**2) * d4 * pi_sym) / Q(3)
            assert chi == rhs
        # Also verify mixed (mu^(k), alpha*x, alpha*mu^(k), x) identity!
        for k in (0, 3, 6):
            u = [Pi4[r][k] / p4[k] for r in range(8)]
            v = x4
            a, b, c, d = u, [alpha * z for z in v], [alpha * z for z in u], v
            chi = (
                sum(a[i] * int(P4[i, j]) * b[j] for i in range(8) for j in range(8))
                + sum(d[i] * int(P4[i, j]) * c[j] for i in range(8) for j in range(8))
                - sum(a[i] * int(G4[i, j]) * d[j] for i in range(8) for j in range(8))
                - sum(b[i] * int(G4[i, j]) * c[j] for i in range(8) for j in range(8))
            )
            ip = sum(u[r] * v[r] for r in range(8))
            rhs = (-(1 - alpha)**2 * (1 - ip) + (1 + alpha + alpha**2) * d4 * (1 + x4[k] / p4[k])) / Q(3)
            assert chi == rhs

    # Verify C_3 (non-C_3-free control) violates BOTH delta <= (1-||x||^2)/38 (by 19x) AND the Pi-corner bound (by 10x)!
    x3, p3, d3, _, M3 = exact_equalizers(C3)
    Pi3 = exact_pi_matrix(M3, d3)
    assert d3 == Q(1, 3) and sum(v**2 for v in x3) == Q(1, 3)
    assert d3 / ((1 - Q(1, 3)) / Q(38)) == Q(19, 1)
    u0 = [Pi3[r][0] / p3[0] for r in range(3)]
    lhs_c3 = Q(19) * d3 * (2 * Pi3[0][0] / (p3[0]**2)) - Q(9) * (2 * Pi3[0][0] * max(Q(0), d3 - Pi3[0][0]) / (p3[0]**2))
    rhs_c3 = 1 - sum(v**2 for v in u0)
    assert lhs_c3 > rhs_c3 and lhs_c3 / rhs_c3 > Q(10, 1)

    # 2c. Theorem v5-B2: Universal C_4 Shortfall Corner-Zero Theorem (exact 4 polynomial factorizations!)
    rng = Random(2026)
    test_ds = [
        [Q(1), Q(4, 5), Q(4, 5), Q(1)],
        [Q(1), Q(7, 8), Q(7, 8), Q(1)],
        [Q(1), Q(1), Q(1), Q(1, 100)],
        [Q(1), Q(1, 2), Q(99, 100), Q(1, 3)],
        [Q(9, 10), Q(8, 10), Q(7, 10), Q(6, 10)],
    ] + [[Q(rng.randint(1, 100), 100) for _ in range(4)] for _ in range(60)]
    for dv in test_ds:
        if all(v == Q(1) for v in dv):
            continue
        xx, pp, dd, _, MM = exact_equalizers(C4, dv)
        PPi = exact_pi_matrix(MM, dd)
        m = max(range(4), key=lambda r: dv[r])
        d0, d1, d2, d3 = dv[m], dv[(m + 1) % 4], dv[(m + 2) % 4], dv[(m + 3) % 4]
        D_den = 27 - 9 * d3 + 3 * d0 * d3 - d0 * d1 * d3
        assert D_den > 0
        k_opp = (m + 2) % 4
        u = [PPi[(m + r) % 4][k_opp] / pp[k_opp] for r in range(4)]
        # Verify the four exact 1-line factorizations identically over Q!
        assert D_den * (u[0] - u[1]) == 3 * d0 * (1 - d3) + (d0 - d1) * d3 >= 0
        assert D_den * (u[2] - u[1]) == (d0 - d1) * (3 - d3) + d0 * d1 * (1 - d3) >= 0
        assert D_den * (u[2] - u[3]) == (d0 - d1) * (5 - d0 + (1 - d0) * (1 - d3)) + (1 - d0) * (3 - d0) * (3 - d3) + d0 * (3 - d0 - 2 * d3) >= 0
        assert D_den * (u[0] - u[3]) == 3 * (1 - d0) + 3 * (1 - d1) + 3 * (1 - d3) + d1 * (d0 - d3) >= 0
        k_c4 = sum(max(Q(0), u[r] - u[(r - 1) % 4]) * max(Q(0), u[(r + 1) % 4] - u[(r + 2) % 4]) for r in range(4))
        assert k_c4 == 0

    # 2d. Barrier v5-B: Exact failure of uniform x_i p_k weighted averaging on C4_(0, 1/5, 1/5, 0)
    dv_b = [Q(1), Q(4, 5), Q(4, 5), Q(1)]
    xb, pb, db, _, Mb = exact_equalizers(C4, dv_b)
    Pib = exact_pi_matrix(Mb, db)
    avg_k, avg_B = Q(0), Q(0)
    for i in range(4):
        nu = [Pib[i][r] / xb[i] for r in range(4)]
        for k in range(4):
            mu = [Pib[r][k] / pb[k] for r in range(4)]
            kk = sum(max(Q(0), nu[r] - mu[(r - 1) % 4]) * max(Q(0), mu[(r + 1) % 4] - nu[(r + 2) % 4]) for r in range(4))
            Bik = sum((nu[r] - mu[r])**2 for r in range(4)) / Q(6)
            avg_k += xb[i] * pb[k] * kk
            avg_B += xb[i] * pb[k] * Bik
    assert avg_k == Q(287510211811, 459647975041011)
    assert avg_B == Q(720523341655, 1378943925123033)
    assert avg_k > avg_B

    # 2e. Exact rational bilateral Pi-cone certs on C10_4adj(eta=1/1000) & prime C7_1pair(r=30)!
    dv10 = [Q(999, 1000) if i in {1, 2, 3, 4} else Q(1) for i in range(10)]
    x10, p10, d10, _, M10 = exact_equalizers(C10, dv10)
    Pi10 = exact_pi_matrix(M10, d10)
    assert min(Pi10[i][j] for i in range(10) for j in range(10)) > 0
    nu4 = [Pi10[4][r] / x10[4] for r in range(10)]
    mu6 = [Pi10[r][6] / p10[6] for r in range(10)]
    C46 = dm_core_exact(C10, nu4, mu6)
    assert sorted((int(i), int(j)) for i, j in zip(*np.nonzero(C46))) == [(2, 3), (4, 5), (4, 6), (5, 6)]
    B46 = sum((nu4[r] - mu6[r])**2 for r in range(10)) / Q(6)
    k23 = (nu4[2] - mu6[9]) * (mu6[3] - nu4[6])
    si45, so45 = nu4[4] - mu6[1], mu6[5] - nu4[8]
    si56, so56 = nu4[5] - mu6[2], mu6[6] - nu4[9]
    assert si45 > 0 and so45 > 0 and si56 > 0 and so56 > 0
    assert nu4[4] < mu6[1] + mu6[2] and mu6[6] < nu4[8] + nu4[9]
    k46_ub = k23 + si45 * (so45 + so56) + (si45 + si56) * so56
    assert k46_ub < B46

    # Prime C7_1pair(r=30): bilateral Pi_blk corner pairs beat EVEN 1/r vertex-diluted B_vtx!
    M_c7_30, s_c7_30 = exact_quotient_M_twisted(C7, [(2, 3)], [30])
    X30, P30, d30, _, _ = solve_quotient_exact(M_c7_30, s_c7_30)
    Pi30 = exact_pi_matrix(M_c7_30, d30)
    vtx_certs = 0
    best_vtx_r = Q(100)
    for i in range(7):
        nu = [Pi30[i][r] / X30[i] for r in range(7)]
        for k in range(7):
            mu = [Pi30[r][k] / P30[k] for r in range(7)]
            Cik = dm_core_exact(C7, nu, mu)
            if is_matching(Cik):
                kv = matching_kernel_exact(C7, Cik, nu, mu)
                Bik_vtx = sum(((nu[r] - mu[r])**2) / Q(6 * s_c7_30[r]) for r in range(7))
                if kv < Bik_vtx:
                    vtx_certs += 1
                if kv / Bik_vtx < best_vtx_r:
                    best_vtx_r = kv / Bik_vtx
    assert vtx_certs >= 3 and best_vtx_r < Q(1, 7)

    print(f"  [PASS] Theorem v5-B1: cubic 2a^3-7a^2+8a-2=0 bracketed in ({float(a_lo):.9f}, {float(a_hi):.9f}),")
    print(f"         exact 4-vector Pi-corner identities verified over Q; C_3 violates delta<=1/38 by 19x.")
    print(f"  [PASS] Theorem v5-B2: Universal C_4 Corner-Zero 4 exact polynomial factorizations verified on 65 profiles.")
    print(f"  [PASS] Barrier v5-B: Exact x_i p_k-average fails on C4_(0,1/5,1/5,0) with ratio {float(avg_k/avg_B):.6f} > 1.")
    print(f"  [PASS] Bilateral Pi-cone certs verified over Q on C10_4adj_1e-3 (k/B <= {float(k46_ub/B46):.6f}) & C7_1pair(30) ({vtx_certs} vtx-diluted certs, min {float(best_vtx_r):.6f}).")


# ---------------------------------------------------------------------------
# SECTION 3 (AXIS v5-3): Theorems v5-C1, v5-C2, v5-C3 & Barrier v5-C
# ---------------------------------------------------------------------------
def verify_section3_axis3_homological_and_classification():
    print("\n" + "=" * 78)
    print("SECTION 3 (AXIS v5-3): H^1 DECOMPOSITION, KODAIRA-SPENCER, & COMPLEX CLASSIFICATION")
    print("=" * 78)

    suite = [
        ("C_4", C4), ("C_7", C7), ("disc6", build_disc6()), ("Sat14", SAT14),
        ("4blk_sat24", BLK_SAT24),
        ("prime_0", from_bitrows(PRIME_ROWS["prime_0"])),
        ("prime_2", from_bitrows(PRIME_ROWS["prime_2"])),
        ("prime_3", from_bitrows(PRIME_ROWS["prime_3"])),
        ("prime_5", from_bitrows(PRIME_ROWS["prime_5"])),
        ("S1_top0_n11", from_bitrows(PRIME_ROWS["S1_top0_n11"])),
    ]

    # 3a. Theorem v5-C1 (Pure/Coupled H^1 decomposition), Theorem v5-C2 (Kodaira-Spencer L^(1), L^(2) subset L(ker R)),
    #     and Theorem v5-C3 / Barrier v5-C (Extended Complex C_tilde^bullet & LES) over BOTH prime fields!
    for name, A in suite:
        n = A.shape[0]
        G = gap_matrix(A)
        T = A.T
        arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
        gaps = [(i, j) for i in range(n) for j in range(n) if G[i, j]]
        revs = [(i, j) for i in range(n) for j in range(n) if T[i, j]]
        gt = gaps + revs
        agt = arcs + gaps + revs
        m, gg = len(arcs), len(gaps)
        ar_idx = {e: k for k, e in enumerate(arcs)}
        ga_idx = {e: k for k, e in enumerate(gaps)}
        rev_idx = {e: k for k, e in enumerate(revs)}
        gt_idx = {e: k for k, e in enumerate(gt)}
        n_gt, n_agt = len(gt), len(agt)

        prev_inv = None
        for mod in PRIMES:
            rng = Random(404 if mod == PRIMES[0] else 909)
            U = np.zeros((n, n), dtype=np.int64)
            for i, j in arcs:
                U[i, j] = rng.randrange(1, mod)

            # Build C^bullet
            L_U = np.zeros((gg, m), dtype=np.int64)
            R_U = np.zeros((gg, m), dtype=np.int64)
            Rt_U = np.zeros((m, gg), dtype=np.int64)
            Lt_U = np.zeros((m, gg), dtype=np.int64)
            for col, (i, j) in enumerate(arcs):
                for r in range(n):
                    if A[r, i] and G[r, j]:
                        L_U[ga_idx[(r, j)], col] = U[r, i]
                for c in range(n):
                    if A[j, c] and G[i, c]:
                        R_U[ga_idx[(i, c)], col] = U[j, c]
            for col, (i, j) in enumerate(gaps):
                for c in range(n):
                    if A[j, c] and A[c, i]:
                        Rt_U[ar_idx[(c, i)], col] = U[j, c]
                for r in range(n):
                    if A[r, i] and A[j, r]:
                        Lt_U[ar_idx[(j, r)], col] = U[r, i]
            d0 = np.vstack([L_U, (mod - R_U) % mod])
            d1 = np.hstack([Rt_U, Lt_U])
            assert np.all((d1 @ d0) % mod == 0)

            rk_L = mod_rank(L_U, mod)
            rk_R = mod_rank(R_U, mod)
            rk_d0 = mod_rank(d0, mod)
            rk_S = mod_rank((Rt_U @ L_U) % mod, mod)
            h0 = m - rk_d0
            h1 = 2 * gg - 2 * rk_d0

            # Exact Pure/Coupled H^1 decomposition (Theorem v5-C1)
            ker_Rt = mod_nullspace(Rt_U, mod)
            ker_Lt = mod_nullspace(Lt_U, mod)
            pure_L = np.hstack([ker_Rt, np.zeros_like(ker_Rt)]) if len(ker_Rt) else np.zeros((0, 2 * gg), dtype=np.int64)
            pure_R = np.hstack([np.zeros_like(ker_Lt), ker_Lt]) if len(ker_Lt) else np.zeros((0, 2 * gg), dtype=np.int64)
            im_d0_rows = d0.T
            h1_L = mod_rank(np.vstack([im_d0_rows, pure_L]), mod) - rk_d0
            h1_R = mod_rank(np.vstack([im_d0_rows, pure_R]), mod) - rk_d0
            h1_pure = mod_rank(np.vstack([im_d0_rows, pure_L, pure_R]), mod) - rk_d0
            h1_inter = h1_L + h1_R - h1_pure
            h1_coup = h1 - h1_pure

            assert h1_L == (gg - rk_L) - (rk_d0 - rk_R)
            assert h1_R == (gg - rk_R) - (rk_d0 - rk_L)
            assert h1_L + h1_R == h1
            assert h1_inter == (rk_L + rk_R - rk_S) - rk_d0
            assert h1_coup == h1_inter
            # Asymmetric one-sided bound beats half-codomain on prime_3 (forces H0 >= 7 instead of 6!)
            asym_cap = min(rk_R + gg - rk_L, rk_L + gg - rk_R)
            assert rk_d0 <= asym_cap
            if name == "prime_3":
                assert asym_cap == 39 and m - asym_cap == 7 and m - gg == 6

            # Theorem v5-C2: Kodaira-Spencer deformation-image bound L(H^0) subset L_U(ker R_U)
            dim_LH0 = 0
            dim_RH0 = 0
            if h0 > 0:
                B_bas = mod_nullspace(d0, mod)
                kerR_bas = mod_nullspace(R_U, mod)
                M_LK = (L_U @ kerR_bas.T) % mod
                L_vecs, R_vecs = [], []
                for bv in B_bas:
                    Bm = np.zeros((n, n), dtype=np.int64)
                    for idx, (i, j) in enumerate(arcs):
                        Bm[i, j] = bv[idx]
                    for r, i in arcs:
                        vec = np.zeros(gg, dtype=np.int64)
                        for j in range(n):
                            if Bm[i, j] and G[r, j]:
                                vec[ga_idx[(r, j)]] = Bm[i, j]
                        if np.any(vec):
                            L_vecs.append(vec)
                    for j, c in arcs:
                        vec = np.zeros(gg, dtype=np.int64)
                        for i in range(n):
                            if Bm[i, j] and G[i, c]:
                                vec[ga_idx[(i, c)]] = Bm[i, j]
                        if np.any(vec):
                            R_vecs.append(vec)
                if L_vecs:
                    L_arr = np.array(L_vecs, dtype=np.int64)
                    dim_LH0 = mod_rank(L_arr, mod)
                    assert mod_rank(np.vstack([M_LK.T, L_arr]), mod) == rk_d0 - rk_R
                if R_vecs:
                    R_arr = np.array(R_vecs, dtype=np.int64)
                    dim_RH0 = mod_rank(R_arr, mod)
                    kerL_bas = mod_nullspace(L_U, mod)
                    M_RK = (R_U @ kerL_bas.T) % mod
                    assert mod_rank(np.vstack([M_RK.T, R_arr]), mod) == rk_d0 - rk_L
                assert h0 + dim_LH0 <= m - rk_R and h0 + dim_RH0 <= m - rk_L
                if name == "4blk_sat24":
                    assert h0 == 16 and dim_LH0 == 16 and dim_RH0 == 16 and m - rk_R == 32
                if name == "disc6":
                    assert dim_LH0 == 0 and dim_RH0 == 0
                if name in ("prime_2", "prime_3"):
                    assert dim_LH0 > 0 and dim_RH0 > 0
                    # Check 2nd-order deformation lift also stays in L_U(ker R_U)!
                    W = np.zeros((n, n), dtype=np.int64)
                    for i, j in arcs:
                        W[i, j] = rng.randrange(1, mod)
                    Bm0 = np.zeros((n, n), dtype=np.int64)
                    for idx, (i, j) in enumerate(arcs):
                        Bm0[i, j] = B_bas[0, idx]
                    WB0 = matmul_mod(W, Bm0, mod)
                    rhs = np.array([WB0[r, j] for r, j in gaps], dtype=np.int64)
                    y = solve_mod_system(M_LK, rhs, mod)
                    assert y is not None
                    b1 = (y @ kerR_bas) % mod
                    Bm1 = np.zeros((n, n), dtype=np.int64)
                    for idx, (i, j) in enumerate(arcs):
                        Bm1[i, j] = b1[idx]
                    WB1 = matmul_mod(W, Bm1, mod)
                    rhs2 = np.array([WB1[r, j] for r, j in gaps], dtype=np.int64)
                    assert solve_mod_system(M_LK, rhs2, mod) is not None

            # Theorem v5-C3 / Barrier v5-C: Extended Complex C_tilde^bullet & LES 0 -> C -> C_tilde -> Q -> 0
            Lt_ext = np.zeros((n_gt, n_agt), dtype=np.int64)
            Rt_ext = np.zeros((n_gt, n_agt), dtype=np.int64)
            for col, (i, j) in enumerate(agt):
                for r in range(n):
                    if A[r, i] and (r, j) in gt_idx:
                        Lt_ext[gt_idx[(r, j)], col] = U[r, i]
                for c in range(n):
                    if A[j, c] and (i, c) in gt_idx:
                        Rt_ext[gt_idx[(i, c)], col] = U[j, c]
            d0_t = np.vstack([Lt_ext, (mod - Rt_ext) % mod])
            D1_L = np.zeros((m, n_gt), dtype=np.int64)
            D1_R = np.zeros((m, n_gt), dtype=np.int64)
            for col, (i, j) in enumerate(gt):
                for c in range(n):
                    if A[j, c] and (i, c) in rev_idx:
                        D1_L[rev_idx[(i, c)], col] = U[j, c]
                for r in range(n):
                    if A[r, i] and (r, j) in rev_idx:
                        D1_R[rev_idx[(r, j)], col] = U[r, i]
            d1_t = np.hstack([D1_L, D1_R])
            assert np.all((d1_t @ d0_t) % mod == 0)
            rk0_t, rk1_t = mod_rank(d0_t, mod), mod_rank(d1_t, mod)
            H0_t, H1_t, H2_t = n_agt - rk0_t, 2 * n_gt - rk0_t - rk1_t, m - rk1_t
            assert H0_t - H1_t + H2_t == m - gg
            assert H2_t == 0  # kills ALL H^2(C^bullet) on 10/10 benchmarks!
            if name == "C_4":
                assert H0_t == 4 and H1_t == 4
            if name == "C_7":
                assert H0_t == 8 and H1_t == 8

            inv = (h0, h1, h1_L, h1_R, h1_coup, dim_LH0, dim_RH0, H0_t, H1_t, H2_t)
            if prev_inv is not None:
                assert inv == prev_inv
            prev_inv = inv

    # 3b. Weighted asymmetric one-sided bonus |h1_L - h1_R|/2 on prime_3, prime_5, prime_6!
    for name, min_frac in [("prime_3", Q(37, 100)), ("prime_5", Q(18, 100)), ("prime_6", Q(53, 100))]:
        A = from_bitrows(PRIME_ROWS[name])
        n = A.shape[0]
        G = gap_matrix(A)
        x, p, _, B, _ = exact_equalizers(A)
        inf_v = Q(1000)
        kerR, kerL = Q(0), Q(0)
        for i in range(n):
            oi = [int(u) for u in np.flatnonzero(A[i])]
            gi = [int(w) for w in np.flatnonzero(G[i])]
            nc, ng = len(oi), len(gi)
            s, t = 0, 1 + nc + ng
            edges = [(s, 1 + iu, x[u]) for iu, u in enumerate(oi)] + [(1 + nc + iw, t, p[w]) for iw, w in enumerate(gi)]
            edges += [(1 + iu, 1 + nc + iw, inf_v) for iu, u in enumerate(oi) for iw, w in enumerate(gi) if A[u, w]]
            vis = dinic_mincut_reach_exact(t + 1, s, t, edges)
            S = [oi[iu] for iu in range(nc) if vis[1 + iu]]
            oS = {w for u in S for w in gi if A[u, w]}
            sur = sum((x[u] for u in S), Q(0)) - sum((p[w] for w in oS), Q(0))
            if sur > 0:
                kerR += p[i] * sur
        for j in range(n):
            ij = [int(u) for u in np.flatnonzero(A[:, j])]
            gj = [int(w) for w in np.flatnonzero(G[j])]
            nc, ng = len(ij), len(gj)
            s, t = 0, 1 + nc + ng
            edges = [(s, 1 + iu, p[u]) for iu, u in enumerate(ij)] + [(1 + nc + iw, t, x[w]) for iw, w in enumerate(gj)]
            edges += [(1 + iu, 1 + nc + iw, inf_v) for iu, u in enumerate(ij) for iw, w in enumerate(gj) if A[w, u]]
            vis = dinic_mincut_reach_exact(t + 1, s, t, edges)
            W = [ij[iu] for iu in range(nc) if vis[1 + iu]]
            iW = {w for u in W for w in gj if A[w, u]}
            sur = sum((p[u] for u in W), Q(0)) - sum((x[w] for w in iW), Q(0))
            if sur > 0:
                kerL += x[j] * sur
        pGp = sum(p[i] * int(G[i, j]) * p[j] for i in range(n) for j in range(n))
        xGx = sum(x[i] * int(G[i, j]) * x[j] for i in range(n) for j in range(n))
        bonus = abs((pGp - xGx) / Q(2) + (kerR - kerL))  # rhoL - rhoR == kerR - kerL!
        assert bonus / B >= min_frac

    # 3c. Exhaustive classification of ALL compressive nontrivial C_3-free bilinear 3-term complexes (Theorem v5-C3)
    prod = {
        ("D", "D"): {"D"}, ("D", "A"): {"A"}, ("D", "T"): {"T"}, ("D", "G"): {"G"},
        ("A", "D"): {"A"}, ("A", "A"): {"A", "G"}, ("A", "T"): {"D", "A", "T", "G"}, ("A", "G"): {"A", "T", "G"},
        ("T", "D"): {"T"}, ("T", "A"): {"D", "A", "T", "G"}, ("T", "T"): {"T", "G"}, ("T", "G"): {"A", "T", "G"},
        ("G", "D"): {"G"}, ("G", "A"): {"A", "T", "G"}, ("G", "T"): {"A", "T", "G"}, ("G", "G"): {"D", "A", "T", "G"},
    }
    # Verify exact multiplication table is attained on {C7, C10, D15, prime_0}
    for r1 in ("D", "A", "T", "G"):
        for r2 in ("D", "A", "T", "G"):
            hit = set()
            for M_A in (C7, C10, D15, from_bitrows(PRIME_ROWS["prime_0"])):
                nn = M_A.shape[0]
                rm = {"D": np.eye(nn, dtype=np.int32), "A": M_A.astype(np.int32),
                      "T": M_A.T.astype(np.int32), "G": gap_matrix(M_A).astype(np.int32)}
                P = (rm[r1] @ rm[r2]) > 0
                for r3 in ("D", "A", "T", "G"):
                    if np.any(P & (rm[r3] > 0)):
                        hit.add(r3)
            assert hit == prod[(r1, r2)]

    def mul_s(S1, S2):
        out = set()
        for a in S1:
            for b in S2:
                out |= prod[(a, b)]
        return frozenset(out)

    nonD = [frozenset(c) for k in range(1, 4) for c in combinations(("A", "T", "G"), k)]
    comp = []
    for ML in ("A", "T", "G"):
        for MR in ("A", "T", "G"):
            for R0 in nonD:
                sL = mul_s({ML}, R0)
                sR = mul_s(R0, {MR})
                for R2 in nonD:
                    reqL = frozenset(s for s in sL if mul_s({s}, {MR}) & R2)
                    reqR = frozenset(t for t in sR if mul_s({ML}, {t}) & R2)
                    if not reqL or not reqR:
                        continue
                    if len(R0) + len(R2) >= len(reqL - {"D"}) + len(reqR - {"D"}) and (reqL != sL or reqR != sR):
                        comp.append((ML, MR, "".join(sorted(R0)), "".join(sorted(reqL - {"D"})),
                                     "".join(sorted(reqR - {"D"})), "".join(sorted(R2))))
    assert comp == [
        ("A", "A", "A", "G", "G", "T"),
        ("A", "A", "AGT", "GT", "GT", "T"),
        ("T", "T", "T", "G", "G", "A"),
        ("T", "T", "AGT", "AG", "AG", "A"),
    ]

    print("  [PASS] Theorem v5-C1: Pure/Coupled H^1 decomposition & asymmetric sharpening verified over both F_p")
    print("         on all 10 fixtures (forces H0>=7 on prime_3; boosts weighted bound by +37%/+18%/+54% on prime_3/5/6).")
    print("  [PASS] Theorem v5-C2: Kodaira-Spencer deformation-image bounds L^(1),L^(2)(H^0) subset L(ker R) verified")
    print("         over both F_p (exact equality 16+16=32 on 4blk_sat24; 0 on disc6).")
    print("  [PASS] Theorem v5-C3 & Barrier v5-C: Exhaustive classification yields EXACTLY 4 compressive C_3-free")
    print("         complexes (C^bullet, C_tilde^bullet & transposes); C_tilde kills H^2=0 on 10/10 but has H^0>0 on C_4, C_7.")


def main():
    verify_section1_axis1_prime_disproof_and_1arc_bound()
    verify_section2_axis2_4vec_and_pi_cone()
    verify_section3_axis3_homological_and_classification()
    print("\n" + "=" * 78)
    print("ALL DATG v5 VERIFICATIONS PASSED (EXIT 0, EXACT Q + F_{10^9+7} + F_{10^9+9}).")
    print("=" * 78)


if __name__ == "__main__":
    main()
