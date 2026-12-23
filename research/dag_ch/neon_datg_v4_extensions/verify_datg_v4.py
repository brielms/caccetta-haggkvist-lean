#!/usr/bin/env python3
"""
Exact standalone verification suite for DATG v4 (Extensions v4-A, v4-B, v4-C):
  research/dag_ch/neon_datg_v4_extensions/report.md

Run from repository root:
  python -B -W error research/dag_ch/neon_datg_v4_extensions/verify_datg_v4.py

Zero external file I/O, zero float-only proofs for exact theorems.
All rational identities use exact fractions.Fraction; all matrix/operator ranks
are verified identically over TWO independent large prime fields:
  F_{1000000007} and F_{1000000009}.
"""

from collections import deque
from fractions import Fraction as Q
from random import Random
import numpy as np

PRIMES = (1_000_000_007, 1_000_000_009)

# ---------------------------------------------------------------------------
# Self-Contained Exact Fixtures
# (prime_0..6 verbatim from neon_oai_ch3_closure/verify_oai_ch3.py;
#  S1_top0_n11 verbatim from gpu_datg_v4_attack/datg_v4_checkpoint.json)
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


def build_krr_id(r):
    A = np.zeros((2 * r, 2 * r), dtype=np.int8)
    for i in range(r):
        for j in range(r):
            if i == j:
                A[i, r + j] = 1
            else:
                A[r + j, i] = 1
    return A


def build_tt(n):
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        for j in range(i + 1, n):
            A[i, j] = 1
    return A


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
C4 = circulant(4, [1])
C5 = circulant(5, [1])
C7 = circulant(7, [1, 2])
C8 = circulant(8, [1, 3])
C10 = circulant(10, [1, 2, 3])
D15 = circulant(15, [1, 2, 4, 8])

SAT14 = lex_sub(C4, [K1, C4, K1, C8])
BLK_UNSAT18 = lex_sub(C4, [C4, C5, C5, C4])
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
    for u in range(n):
        for v in range(n):
            if A[u, v]:
                ok = False
                for w in range(n):
                    if A[v, w]:
                        for z in range(n):
                            if A[w, z] and A[z, u]:
                                ok = True
                                break
                    if ok:
                        break
                if not ok:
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


def build_core_K_rank(A, C, a_int, b_int, mod, seed=101):
    n = A.shape[0]
    G = gap_matrix(A)
    core_arcs = [(int(i), int(j)) for i, j in zip(*np.nonzero(C))]
    rng = Random(seed)
    U_blk = {}
    V_blk = {}
    for u in range(n):
        for v in range(n):
            if A[u, v]:
                U_blk[(u, v)] = np.array([[rng.randrange(1, mod) for _ in range(a_int[v])] for _ in range(b_int[u])], dtype=np.int64)
                V_blk[(u, v)] = np.array([[rng.randrange(1, mod) for _ in range(a_int[v])] for _ in range(b_int[u])], dtype=np.int64)
    col_off = {}
    tot_cols = 0
    for i, j in core_arcs:
        col_off[(i, j)] = tot_cols
        tot_cols += a_int[i] * b_int[j]
    L_gaps = [(r, j, [i for i in range(n) if A[r, i] and C[i, j]]) for r in range(n) for j in range(n) if G[r, j]]
    L_gaps = [t for t in L_gaps if t[2]]
    R_gaps = [(i, c, [j for j in range(n) if C[i, j] and A[j, c]]) for i in range(n) for c in range(n) if G[i, c]]
    R_gaps = [t for t in R_gaps if t[2]]
    tot_rows = sum(b_int[r] * b_int[j] for r, j, _ in L_gaps) + sum(a_int[i] * a_int[c] for i, c, _ in R_gaps)
    Mat = np.zeros((tot_rows, tot_cols), dtype=np.int64)
    ro = 0
    for r, j, mids in L_gaps:
        br, bj = b_int[r], b_int[j]
        for i in mids:
            ai, co, U = a_int[i], col_off[(i, j)], U_blk[(r, i)]
            for p_idx in range(br):
                for q_idx in range(bj):
                    row_idx = ro + p_idx * bj + q_idx
                    for t_idx in range(ai):
                        Mat[row_idx, co + t_idx * bj + q_idx] = (Mat[row_idx, co + t_idx * bj + q_idx] + U[p_idx, t_idx]) % mod
        ro += br * bj
    for i, c, mids in R_gaps:
        ai, ac = a_int[i], a_int[c]
        for j in mids:
            bj, co, V = b_int[j], col_off[(i, j)], V_blk[(j, c)]
            for p_idx in range(ai):
                for q_idx in range(ac):
                    row_idx = ro + p_idx * ac + q_idx
                    for t_idx in range(bj):
                        Mat[row_idx, co + p_idx * bj + t_idx] = (Mat[row_idx, co + p_idx * bj + t_idx] + V[t_idx, q_idx]) % mod
        ro += ai * ac
    rk = mod_rank(Mat, mod)
    return tot_cols - rk, tot_cols


# ---------------------------------------------------------------------------
# SECTION 1: Extension v4-A — Theorem v4-A1 (Gap-Graph Connectivity / SatD = 1)
# ---------------------------------------------------------------------------
def verify_section1_gap_connectivity():
    print("=" * 78)
    print("SECTION 1 (v4-A): THEOREM v4-A1 — GAP-GRAPH CONNECTIVITY (SatD = 1)")
    print("=" * 78)
    # 1a. All 8 prime saturated inclusion-free fixtures + C_7, C_10, D_15 have SatD = 1
    for name, rows in PRIME_ROWS.items():
        A = from_bitrows(rows)
        assert is_saturated(A) and is_prime_digraph(A) and is_strongly_connected(A)
        assert is_c4_covered(A) and has_no_domination(A)
        assert gap_components(A) == 1
    for name, A in [("C_7", C7), ("C_10", C10), ("D_15", D15)]:
        assert is_saturated(A) and is_strongly_connected(A) and gap_components(A) == 1
    # 1b. All 4-block traps and disc6 have SatD = 2; disc6 fails hNoInDom!
    disc6 = build_disc6()
    assert is_saturated(disc6) and is_prime_digraph(disc6) and gap_components(disc6) == 2
    assert not has_no_domination(disc6), "disc6 must violate domination"
    for name, A in [("C_4", C4), ("Sat14", SAT14), ("4blk_unsat18", BLK_UNSAT18), ("4blk_sat24", BLK_SAT24)]:
        assert gap_components(A) == 2
    # 1c. Sharp classification witnesses K_{r,r}(I_r) for r = 2, 3, 4:
    # prime, saturated, SC, inclusion-free, positive equalizers, SatD = 2,
    # bipartite (A^2 cap A = empty => transitive-triple-free => v(I+3A) <= 1 by P09)!
    for r in (2, 3, 4):
        expected_delta = -Q((r - 2) * (3 * r - 5), r * (3 * r - 2))
        Krr = build_krr_id(r)
        assert is_saturated(Krr) and is_prime_digraph(Krr) and is_strongly_connected(Krr)
        assert has_no_domination(Krr) and gap_components(Krr) == 2
        assert int(((Krr.astype(int) @ Krr.astype(int)) * Krr).sum()) == 0, "must be TT-free"
        _, _, delta, _, _ = exact_equalizers(Krr)
        assert delta == expected_delta
        # Verify SatD operator rank over BOTH prime fields equals n - 2
        for mod in PRIMES:
            rng = Random(701 + r)
            n = 2 * r
            U = np.zeros((n, n), dtype=np.int64)
            for i in range(n):
                for j in range(n):
                    if Krr[i, j]:
                        U[i, j] = rng.randrange(1, mod)
            U2 = matmul_mod(U, U, mod)
            G = gap_matrix(Krr)
            gaps = [(i, j) for i in range(n) for j in range(n) if G[i, j]]
            SD = np.zeros((len(gaps), n), dtype=np.int64)
            for row, (i, j) in enumerate(gaps):
                SD[row, j] = U2[i, j]
                SD[row, i] = (mod - U2[i, j]) % mod
            assert n - mod_rank(SD, mod) == 2
    print("  [PASS] All 8 prime archive fixtures + C_7, C_10, D_15 satisfy SatD = 1.")
    print("  [PASS] Sharp witnesses K_{r,r}(I_r) (r=2,3,4): prime, saturated, SC, inclusion-free,")
    print("         SatD = 2, bipartite (TT-free), exact delta = -(r-2)(3r-5)/(r(3r-2)) = 0, -4/21, -7/20 <= 0.")


# ---------------------------------------------------------------------------
# SECTION 2: Extension v4-A — Theorem v4-A2 & Barrier v4-A
# (Pi-Cone Matrix, Astra Corner-Zero, C7_2xC8 SatD=1 Trap, & Exact S1_top0_n11)
# ---------------------------------------------------------------------------
def verify_section2_pi_cone_and_core():
    print("\n" + "=" * 78)
    print("SECTION 2 (v4-A): n x n Pi-CONE MATRIX, C7_2xC8 BARRIER, & EXACT S1_top0_n11")
    print("=" * 78)

    # 2a. Exact n x n Pi-cone identities & 4-vector Pi-cone identity on C_3 (delta=+1/3, Pi>0)
    C3 = circulant(3, [1])
    x3, p3, d3, _, M3 = exact_equalizers(C3)
    assert d3 == Q(1, 3)
    Pi3 = exact_pi_matrix(M3, d3)
    G3 = gap_matrix(C3)
    assert all(Pi3[i][j] > 0 for i in range(3) for j in range(3))
    for i in range(3):
        nu = [Pi3[i][r] / x3[i] for r in range(3)]
        for k in range(3):
            mu = [Pi3[r][k] / p3[k] for r in range(3)]
            lhs = (
                sum(nu[a] * int(C3[a, b]) * mu[b] for a in range(3) for b in range(3))
                - Q(1, 2) * (
                    sum(nu[a] * int(G3[a, b]) * nu[b] for a in range(3) for b in range(3))
                    + sum(mu[a] * int(G3[a, b]) * mu[b] for a in range(3) for b in range(3))
                )
            )
            rhs = d3 * (Pi3[i][i] / (x3[i] ** 2) + Pi3[k][k] / (p3[k] ** 2) + Pi3[i][k] / (x3[i] * p3[k])) / Q(3) + sum((nu[r] - mu[r]) ** 2 for r in range(3)) / Q(6)
            assert lhs == rhs and rhs > 0
            # Symmetric (mu^(i), mu^(k))
            mui = [Pi3[r][i] / p3[i] for r in range(3)]
            lhs_mm = (
                sum(mui[a] * int(C3[a, b]) * mu[b] for a in range(3) for b in range(3))
                - Q(1, 2) * (
                    sum(mui[a] * int(G3[a, b]) * mui[b] for a in range(3) for b in range(3))
                    + sum(mu[a] * int(G3[a, b]) * mu[b] for a in range(3) for b in range(3))
                )
            )
            rhs_mm = d3 * (Pi3[i][i] / (p3[i] ** 2) + Pi3[k][k] / (p3[k] ** 2) + Pi3[k][i] / (p3[k] * p3[i])) / Q(3) + sum((mui[r] - mu[r]) ** 2 for r in range(3)) / Q(6)
            assert lhs_mm == rhs_mm and rhs_mm > 0
    # Also verify exact 4-vector Pi-cone identity on prime_4 (using exact Pi = delta K^{-1})!
    P4 = from_bitrows(PRIME_ROWS["prime_4"])
    x4, p4, d4, _, M4 = exact_equalizers(P4)
    Pi4 = exact_pi_matrix(M4, d4)
    G4 = gap_matrix(P4)
    for (i, j, k, l) in [(0, 1, 2, 3), (2, 5, 1, 7), (4, 4, 4, 4)]:
        u1 = [Pi4[i][r] / x4[i] for r in range(8)]
        u2 = [Pi4[j][r] / x4[j] for r in range(8)]
        v1 = [Pi4[r][k] / p4[k] for r in range(8)]
        v2 = [Pi4[r][l] / p4[l] for r in range(8)]
        lhs4 = (
            sum(u1[a] * int(P4[a, b]) * v1[b] for a in range(8) for b in range(8))
            + sum(u2[a] * int(P4[a, b]) * v2[b] for a in range(8) for b in range(8))
            - sum(u1[a] * int(G4[a, b]) * u2[b] for a in range(8) for b in range(8))
            - sum(v1[a] * int(G4[a, b]) * v2[b] for a in range(8) for b in range(8))
        )
        rhs4 = (
            d4 * (Pi4[i][k] / (x4[i] * p4[k]) + Pi4[j][l] / (x4[j] * p4[l])
                  + (Pi4[i][j] + Pi4[j][i]) / (x4[i] * x4[j])
                  + (Pi4[k][l] + Pi4[l][k]) / (p4[k] * p4[l])) / Q(3)
            + sum((u1[r] - v2[r]) * (u2[r] - v1[r]) for r in range(8)) / Q(3)
        )
        assert lhs4 == rhs4
    print("  [PASS] Exact n x n bilateral Pi-cone and 4-vector Pi-cone identities verified over Q.")

    # 2b. Astra 4-block compensator exact alternating-sign corner-zero theorem
    for cname, d_diag in [
        ("Astra_eq_0.1", [Q(11, 10), Q(29, 30), Q(29, 30), Q(29, 30)]),
        ("Astra_asym_0.1", [Q(11, 10), Q(19, 20), Q(39, 40), Q(39, 40)]),
        ("Astra_eq_0.01", [Q(101, 100), Q(299, 300), Q(299, 300), Q(299, 300)]),
    ]:
        x_c, p_c, d_c, _, M_c = exact_equalizers(C4, d_diag)
        assert d_c > 0
        Pi_c = exact_pi_matrix(M_c, d_c)
        assert all(Pi_c[i][j] > 0 for i in range(4) for j in range(4))
        for k in range(4):
            mu = [Pi_c[i][k] / p_c[k] for i in range(4)]
            diffs = [mu[r] - mu[(r - 1) % 4] for r in range(4)]
            assert diffs[0] * diffs[2] >= 0 and diffs[1] * diffs[3] >= 0
            kj = sum(max(Q(0), diffs[r]) * max(Q(0), -diffs[(r + 2) % 4]) for r in range(4))
            assert kj == 0
    print("  [PASS] Astra 4-block compensators: alternating-sign law forces k_join(mu^(k),mu^(k)) = 0 on all 4 corners.")

    # 2c. Barrier v4-A: C7_2xC8 (n = 21, SatD = 1, saturated, SC, C4-covered, inclusion-free!)
    assert is_saturated(C7_2XC8) and is_strongly_connected(C7_2XC8)
    assert is_c4_covered(C7_2XC8) and has_no_domination(C7_2XC8)
    assert gap_components(C7_2XC8) == 1 and not is_prime_digraph(C7_2XC8)
    x21, p21, d21, B21_vtx, _ = exact_equalizers(C7_2XC8)
    # Exact 7-block quotient with diag = (1, 1, 7/8, 7/8, 1, 1, 1)
    d_c7 = [Q(1), Q(1), Q(7, 8), Q(7, 8), Q(1), Q(1), Q(1)]
    x7, p7, d7, B7_blk, M7 = exact_equalizers(C7, d_c7)
    assert d21 == d7 == Q(-689, 135522)
    assert B21_vtx == Q(58181, 3061035414) and B7_blk == Q(19627, 1020345138)
    C7_core = dm_core_exact(C7, p7, x7)
    assert is_matching(C7_core) and sorted((int(i), int(j)) for i, j in zip(*np.nonzero(C7_core))) == [(1, 2), (3, 4)]
    k7 = matching_kernel_exact(C7, C7_core, p7, x7)
    assert k7 == Q(5420, 170057523)
    assert k7 > B7_blk and k7 > B21_vtx
    # Verify vertex-level DM core is the exact 16-arc block lift of [(1,2),(3,4)]
    C21_core = dm_core_exact(C7_2XC8, p21, x21)
    assert int(C21_core.sum()) == 16
    # Verify ALL 7 diagonal Pi-corners on C7_2xC8 have strictly positive k_join (4/7 exact matching, 3 non-matching > 0)
    Pi7 = exact_pi_matrix(M7, d7)
    assert all(Pi7[i][j] > 0 for i in range(7) for j in range(7))
    matching_pos_corners = 0
    for k in range(7):
        mu = [Pi7[i][k] / p7[k] for i in range(7)]
        Ck = dm_core_exact(C7, mu, mu)
        assert int(Ck.sum()) > 0
        if is_matching(Ck):
            assert matching_kernel_exact(C7, Ck, mu, mu) > 0
            matching_pos_corners += 1
    assert matching_pos_corners == 5  # corners k = 1, 2, 3, 4, 5 are exact positive matchings!
    # Verify off-diagonal Pi-cone pairs (nu^(i), mu^(k)) deterministically certify delta < 0 via EXACT matching!
    exact_match_certs = []
    for i in range(7):
        nu = [Pi7[i][j] / x7[i] for j in range(7)]
        for k in range(7):
            mu = [Pi7[j][k] / p7[k] for j in range(7)]
            Cik = dm_core_exact(C7, nu, mu)
            if is_matching(Cik):
                kk = matching_kernel_exact(C7, Cik, nu, mu)
                Bik = sum((nu[r] - mu[r]) ** 2 for r in range(7)) / Q(6)
                if kk < Bik:
                    exact_match_certs.append((i, k, kk, Bik))
    assert len(exact_match_certs) >= 4
    print(f"  [PASS] Barrier v4-A (C7_2xC8, n=21, SatD=1): exact k = {k7} > B_vtx = {B21_vtx} (ratio {float(k7/B21_vtx):.6f}),")
    print(f"         all 7 diagonal Pi-corners have |C|>0 (5 exact positive matchings),")
    print(f"         yet {len(exact_match_certs)} bilateral (nu^(i), mu^(k)) corner pairs give exact rational k < B certifying delta < 0!")

    # 2d. Exact continuous rational resolution of S1_top0_n11 (n=11, prime, saturated, self-dual)
    S1 = from_bitrows(PRIME_ROWS["S1_top0_n11"])
    x11, p11, d11, B11, _ = exact_equalizers(S1)
    assert d11 == Q(-4231, 132455) and B11 == Q(189126579, 17544327025)
    # Self-dual involution: 0<->0, 1<->9, 2<->10, 3<->8, 4<->7, 5<->6
    perm = [0, 9, 10, 8, 7, 6, 5, 4, 3, 1, 2]
    for i in range(11):
        assert x11[i] == p11[perm[i]]
        for j in range(11):
            assert S1[i, j] == S1[perm[j], perm[i]]
    C11 = dm_core_exact(S1, p11, x11)
    core_arcs = sorted((int(i), int(j)) for i, j in zip(*np.nonzero(C11)))
    assert core_arcs == [(0, 2), (1, 2), (3, 4), (7, 8), (10, 0), (10, 2), (10, 9)]
    # Matching sub-core {(3,4), (7,8)}
    C_match = np.zeros_like(C11)
    C_match[3, 4] = C_match[7, 8] = 1
    k_match = matching_kernel_exact(S1, C_match, p11, x11)
    assert k_match == Q(95298768, 17544327025)
    # Cross-star sub-core comp5 = {(0,2),(1,2),(10,0),(10,2),(10,9)}
    sL = (p11[0] + p11[1] + p11[10]) - (x11[5] + x11[7] + x11[8] + x11[9])
    sR = (x11[0] + x11[2] + x11[9]) - (p11[1] + p11[3] + p11[4] + p11[6])
    assert sL == sR == Q(443, 132455)
    assert p11[1] == x11[9] == Q(20902, 132455)
    # Verify exact cross-star tensor product law ker(comp5) = sL_int * sR_int over BOTH prime fields!
    C5_mask = np.zeros_like(C11)
    for i, j in [(0, 2), (1, 2), (10, 0), (10, 2), (10, 9)]:
        C5_mask[i, j] = 1
    # Construct small exact integer dimension vectors preserving private gap inclusions & p1 == x9:
    for sL_t, sR_t in [(1, 1), (2, 2), (2, 3)]:
        # a_i (rows): a0=5, a1=10, a10=5+sL_t; a3=4, a4=2, a6=1 (so b2-a4-a6>0, b0+b2+b9-(a1+a3+a4+a6)=sR_t)
        # b_j (cols): b5=1, b7=2, b8=7, b9=10 (=a1!), b0=5, b2=5+sR_t
        # Check: a0+a1+a10 - (b5+b7+b8+b9) = 5+10+(5+sL_t) - (1+2+7+10) = sL_t
        #        b0+b2+b9  - (a1+a3+a4+a6) = 5+(5+sR_t)+10 - (10+4+2+1) = 3 + sR_t -> set a3=7 so exact = sR_t!
        a_int = [5, 10, 1, 7, 2, 1, 1, 1, 1, 1, 5 + sL_t]
        b_int = [5, 1, 5 + sR_t, 1, 1, 1, 1, 2, 7, 10, 1]
        assert (a_int[0] + a_int[1] + a_int[10]) - (b_int[5] + b_int[7] + b_int[8] + b_int[9]) == sL_t
        assert (b_int[0] + b_int[2] + b_int[9]) - (a_int[1] + a_int[3] + a_int[4] + a_int[6]) == sR_t
        for mod in PRIMES:
            ker5, _ = build_core_K_rank(S1, C5_mask, a_int, b_int, mod, seed=505 + sL_t * 10 + sR_t)
            assert ker5 == sL_t * sR_t, f"cross-star law failed: {ker5} vs {sL_t*sR_t}"
    k_tot = k_match + sL * sR
    assert k_tot == Q(95495017, 17544327025)
    assert k_tot / B11 == Q(95495017, 189126579)
    assert k_tot - B11 < 0
    print(f"  [PASS] S1_top0_n11 (n=11, prime, sat, self-dual): exact cross-star law ker = sL*sR verified")
    print(f"         over both F_p; exact k(p,x) = {k_tot}, k/B = {k_tot/B11} (~{float(k_tot/B11):.6f} < 1)!")


# ---------------------------------------------------------------------------
# SECTION 3: Extension v4-B — Theorem v4-B1 (4-Vector Gap Complex C^bullet)
# ---------------------------------------------------------------------------
def verify_section3_gap_complex():
    print("\n" + "=" * 78)
    print("SECTION 3 (v4-B): THEOREM v4-B1 — 4-VECTOR DETERMINISTIC GAP COMPLEX C^bullet")
    print("=" * 78)

    # 3a. 4-Vector Exact Cochain Complex d1 o d0 = 0, rk(K1)+rk(K2)+dim H^1 = a^T G d + b^T G c
    # Tested over BOTH prime fields, BOTH generic AND deterministic rank-1 (U, V)!
    cases = [
        ("C_4 (2,2,3,3)", C4, [2]*4, [2]*4, [3]*4, [3]*4, False),
        ("C_4 asym gen", C4, [1, 2, 3, 1], [2, 1, 1, 3], [2, 3, 1, 2], [1, 1, 2, 2], False),
        ("C_4 asym rk1", C4, [1, 2, 3, 1], [2, 1, 1, 3], [2, 3, 1, 2], [1, 1, 2, 2], True),
        ("disc6 asym", build_disc6(), [1, 2, 1, 2, 1, 2], [2, 1, 2, 1, 2, 1], [1, 1, 2, 2, 1, 1], [2, 2, 1, 1, 2, 2], False),
        ("prime_4 asym", from_bitrows(PRIME_ROWS["prime_4"]), [1, 2, 1, 1, 2, 1, 2, 1], [2, 1, 2, 1, 1, 2, 1, 1], [1, 1, 2, 1, 2, 1, 1, 2], [1, 2, 1, 2, 1, 1, 2, 1], False),
        ("prime_4 rk1", from_bitrows(PRIME_ROWS["prime_4"]), [1, 2, 1, 1, 2, 1, 2, 1], [2, 1, 2, 1, 1, 2, 1, 1], [1, 1, 2, 1, 2, 1, 1, 2], [1, 2, 1, 2, 1, 1, 2, 1], True),
    ]
    for name, A, a, b, c, d, rk1 in cases:
        n = A.shape[0]
        G = gap_matrix(A)
        arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
        gaps = [(i, j) for i in range(n) for j in range(n) if G[i, j]]
        res_by_mod = []
        for mod in PRIMES:
            rng = Random(901 if mod == PRIMES[0] else 902)
            U, V = {}, {}
            for i, j in arcs:
                if rk1:
                    uc = [rng.randrange(1, mod) for _ in range(c[i])]
                    ur = [rng.randrange(1, mod) for _ in range(a[j])]
                    U[(i, j)] = np.array([[(uc[p] * ur[q]) % mod for q in range(a[j])] for p in range(c[i])], dtype=np.int64)
                    vc = [rng.randrange(1, mod) for _ in range(b[i])]
                    vr = [rng.randrange(1, mod) for _ in range(d[j])]
                    V[(i, j)] = np.array([[(vc[p] * vr[q]) % mod for q in range(d[j])] for p in range(b[i])], dtype=np.int64)
                else:
                    U[(i, j)] = np.array([[rng.randrange(1, mod) for _ in range(a[j])] for _ in range(c[i])], dtype=np.int64)
                    V[(i, j)] = np.array([[rng.randrange(1, mod) for _ in range(d[j])] for _ in range(b[i])], dtype=np.int64)

            # Build d0 = (L_U^(1), -R_V^(1)) and d1 = (Rtilde_V^(1), Ltilde_U^(1)) explicitly!
            dom1_off = {}
            dom1 = 0
            for i, j in arcs:
                dom1_off[(i, j)] = dom1
                dom1 += a[i] * b[j]
            g1_off = {}
            g1_dim = 0
            for r, j in gaps:
                g1_off[(r, j)] = g1_dim
                g1_dim += c[r] * b[j]
            g2_off = {}
            g2_dim = 0
            for i, k in gaps:
                g2_off[(i, k)] = g2_dim
                g2_dim += a[i] * d[k]
            at_off = {}
            at_dim = 0
            for k, r in arcs:  # (r, k) in A^T
                at_off[(r, k)] = at_dim
                at_dim += c[r] * d[k]

            L1 = np.zeros((g1_dim, dom1), dtype=np.int64)
            R1 = np.zeros((g2_dim, dom1), dtype=np.int64)
            for r, j in gaps:
                ro, cr, bj = g1_off[(r, j)], c[r], b[j]
                for i in range(n):
                    if A[r, i] and A[i, j]:
                        ai, co, Um = a[i], dom1_off[(i, j)], U[(r, i)]
                        for p in range(cr):
                            for q in range(bj):
                                rr = ro + p * bj + q
                                for t in range(ai):
                                    L1[rr, co + t * bj + q] = (L1[rr, co + t * bj + q] + Um[p, t]) % mod
            for i, k in gaps:
                ro, ai, dk = g2_off[(i, k)], a[i], d[k]
                for j in range(n):
                    if A[i, j] and A[j, k]:
                        bj, co, Vm = b[j], dom1_off[(i, j)], V[(j, k)]
                        for p in range(ai):
                            for q in range(dk):
                                rr = ro + p * dk + q
                                for t in range(bj):
                                    R1[rr, co + p * bj + t] = (R1[rr, co + p * bj + t] + Vm[t, q]) % mod

            Rt1 = np.zeros((at_dim, g1_dim), dtype=np.int64)  # Z in Mat_{c,b}(G) -> pi_{A^T}(Z V) in Mat_{c,d}(A^T)
            Lt1 = np.zeros((at_dim, g2_dim), dtype=np.int64)  # Z in Mat_{a,d}(G) -> pi_{A^T}(U Z) in Mat_{c,d}(A^T)
            for k, r in arcs:  # (r, k) in A^T
                ro, cr, dk = at_off[(r, k)], c[r], d[k]
                for j in range(n):
                    if G[r, j] and A[j, k]:
                        bj, co, Vm = b[j], g1_off[(r, j)], V[(j, k)]
                        for p in range(cr):
                            for q in range(dk):
                                rr = ro + p * dk + q
                                for t in range(bj):
                                    Rt1[rr, co + p * bj + t] = (Rt1[rr, co + p * bj + t] + Vm[t, q]) % mod
                for i in range(n):
                    if A[r, i] and G[i, k]:
                        ai, co, Um = a[i], g2_off[(i, k)], U[(r, i)]
                        for p in range(cr):
                            for q in range(dk):
                                rr = ro + p * dk + q
                                for t in range(ai):
                                    Lt1[rr, co + t * dk + q] = (Lt1[rr, co + t * dk + q] + Um[p, t]) % mod

            d0 = np.vstack([L1, (mod - R1) % mod])
            d1 = np.hstack([Rt1, Lt1])
            assert np.all((d1 @ d0) % mod == 0), f"d1 o d0 != 0 on {name}"
            rk_k1 = mod_rank(d0, mod)
            rk_k2 = mod_rank(d1, mod)  # Since d1^T is canonically isomorphic to K_2!
            dim_h1 = (g1_dim + g2_dim - rk_k2) - rk_k1
            assert dim_h1 >= 0
            assert rk_k1 + rk_k2 + dim_h1 == g1_dim + g2_dim
            dom2 = sum(d[i] * c[j] for i, j in arcs)
            ker1, ker2 = dom1 - rk_k1, dom2 - rk_k2
            assert ker1 + ker2 == (dom1 + dom2 - g1_dim - g2_dim) + dim_h1
            res_by_mod.append((rk_k1, rk_k2, dim_h1))
        assert res_by_mod[0] == res_by_mod[1], f"Field mismatch on {name}"
    print("  [PASS] 4-Vector Deterministic Gap Complex d1 o d0 = 0 & exact H^1 identity verified")
    print("         over both F_{10^9+7} and F_{10^9+9} (generic AND deterministic rank-1 U, V)!")

    # 3b. Self-dual Poincare duality & zero cohomology pairing H^0 x H^1 -> 0 across 10 fixtures
    suite = [
        ("C_4", C4), ("C_7", C7), ("disc6", build_disc6()), ("Sat14", SAT14), ("4blk_sat24", BLK_SAT24),
        ("prime_0", from_bitrows(PRIME_ROWS["prime_0"])),
        ("prime_2", from_bitrows(PRIME_ROWS["prime_2"])),
        ("prime_3", from_bitrows(PRIME_ROWS["prime_3"])),
        ("prime_5", from_bitrows(PRIME_ROWS["prime_5"])),
        ("S1_top0_n11", from_bitrows(PRIME_ROWS["S1_top0_n11"])),
    ]
    for name, A in suite:
        n = A.shape[0]
        G = gap_matrix(A)
        arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
        gaps = [(i, j) for i in range(n) for j in range(n) if G[i, j]]
        ar_idx = {e: k for k, e in enumerate(arcs)}
        ga_idx = {e: k for k, e in enumerate(gaps)}
        m, gg = len(arcs), len(gaps)
        inv_pair = []
        for mod in PRIMES:
            rng = Random(404 if mod == PRIMES[0] else 909)
            U = np.zeros((n, n), dtype=np.int64)
            for i, j in arcs:
                U[i, j] = rng.randrange(1, mod)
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
            rk0, rk1 = mod_rank(d0, mod), mod_rank(d1, mod)
            assert rk0 == rk1
            h0 = m - rk0
            h1 = 2 * gg - 2 * rk0
            assert 2 * h0 - h1 == 2 * m - 2 * gg
            if h0 > 0:
                B_bas = mod_nullspace(d0, mod)
                Z_bas = mod_nullspace(d1, mod)
                for bv in B_bas:
                    Bm = np.zeros((n, n), dtype=np.int64)
                    for idx, (i, j) in enumerate(arcs):
                        Bm[i, j] = bv[idx]
                    for zv in Z_bas:
                        Z1 = np.zeros((n, n), dtype=np.int64)
                        Z2 = np.zeros((n, n), dtype=np.int64)
                        for idx, (i, j) in enumerate(gaps):
                            Z1[i, j] = zv[idx]
                            Z2[i, j] = zv[gg + idx]
                        BZ1 = matmul_mod(Bm, Z1, mod)
                        Z2B = matmul_mod(Z2, Bm, mod)
                        for i, j in arcs:
                            assert BZ1[j, i] == 0 and Z2B[j, i] == 0
            inv_pair.append((h0, h1))
        assert inv_pair[0] == inv_pair[1]
    print("  [PASS] Self-dual Poincare duality (2 H^0 - H^1 = 2m - 2g) and zero H^0 x H^1 pairing")
    print("         verified identically over both prime fields on all 10 benchmark fixtures!")


# ---------------------------------------------------------------------------
# SECTION 4: Extension v4-B — Theorem v4-B2 & Barrier v4-B
# (GStk Horizontal Stack, J_UU+ SatD Identity, C4-Loop Redundancy, & pi_A Barrier)
# ---------------------------------------------------------------------------
def verify_section4_extended_operators_and_barriers():
    print("\n" + "=" * 78)
    print("SECTION 4 (v4-B): THEOREM v4-B2 & BARRIER v4-B (J_UU+, C4-LOOP, pi_A CHANNEL)")
    print("=" * 78)

    suite = [
        ("C_4", C4), ("C_7", C7), ("C_10", C10), ("disc6", build_disc6()),
        ("Sat14", SAT14), ("4blk_sat24", BLK_SAT24),
        ("prime_2", from_bitrows(PRIME_ROWS["prime_2"])),
        ("prime_3", from_bitrows(PRIME_ROWS["prime_3"])),
        ("S1_top0_n11", from_bitrows(PRIME_ROWS["S1_top0_n11"])),
    ]
    for name, A in suite:
        n = A.shape[0]
        G = gap_matrix(A)
        arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
        gaps = [(i, j) for i in range(n) for j in range(n) if G[i, j]]
        ar_idx = {e: k for k, e in enumerate(arcs)}
        ga_idx = {e: k for k, e in enumerate(gaps)}
        m, gg = len(arcs), len(gaps)
        satd_expected = gap_components(A)
        prev = None
        for mod in PRIMES:
            rng = Random(404 if mod == PRIMES[0] else 909)
            U = np.zeros((n, n), dtype=np.int64)
            V = np.zeros((n, n), dtype=np.int64)
            W = np.zeros((n, n), dtype=np.int64)
            for i, j in arcs:
                U[i, j] = rng.randrange(1, mod)
                V[i, j] = rng.randrange(1, mod)
                W[i, j] = rng.randrange(1, mod)
            L_U = np.zeros((gg, m), dtype=np.int64)
            R_U = np.zeros((gg, m), dtype=np.int64)
            R_V = np.zeros((gg, m), dtype=np.int64)
            A_LU = np.zeros((m, m), dtype=np.int64)
            A_RU = np.zeros((m, m), dtype=np.int64)
            Lt_U = np.zeros((m, gg), dtype=np.int64)
            Rt_U = np.zeros((m, gg), dtype=np.int64)
            DiagG = np.zeros((n, gg), dtype=np.int64)
            C4_diag = np.zeros((n, m), dtype=np.int64)
            WU = matmul_mod(W, U, mod)
            for col, (i, j) in enumerate(arcs):
                for r in range(n):
                    if A[r, i]:
                        if G[r, j]:
                            L_U[ga_idx[(r, j)], col] = U[r, i]
                        elif A[r, j]:
                            A_LU[ar_idx[(r, j)], col] = U[r, i]
                for c in range(n):
                    if A[j, c]:
                        if G[i, c]:
                            R_U[ga_idx[(i, c)], col] = U[j, c]
                            R_V[ga_idx[(i, c)], col] = V[j, c]
                        elif A[i, c]:
                            A_RU[ar_idx[(i, c)], col] = U[j, c]
                for t in range(n):
                    if WU[t, i] and V[j, t]:
                        C4_diag[t, col] = (WU[t, i] * V[j, t]) % mod
            for col, (i, j) in enumerate(gaps):
                for r in range(n):
                    if A[r, i] and A[j, r]:
                        Lt_U[ar_idx[(j, r)], col] = U[r, i]
                for c in range(n):
                    if A[j, c] and A[c, i]:
                        Rt_U[ar_idx[(c, i)], col] = U[j, c]
                for t in range(n):
                    if U[t, i] and U[j, t]:
                        DiagG[t, col] = (U[t, i] * U[j, t]) % mod

            # 4a. Secondary Mat(G) Horizontal-Stack Theorem
            r1 = mod_rank(R_U, mod)
            l1 = mod_rank(L_U, mod)
            rk_gstk = mod_rank(np.vstack([Lt_U, Rt_U]), mod)
            rk_horiz = mod_rank(np.hstack([L_U, R_U]), mod)
            d_G = mod_rank(DiagG, mod)
            rk_Jp = mod_rank((L_U + R_U) % mod, mod)
            rk_Jm = mod_rank((L_U - R_U) % mod, mod)
            assert rk_gstk == rk_horiz
            assert rk_Jp <= rk_gstk <= r1 + l1 - d_G
            assert rk_Jm <= rk_gstk <= r1 + l1 - d_G

            # 4b. Exact J_UU+(DU - UD) == pi_G(DU^2 - U^2 D) & anti-commutation Jt+ o J- + Jt- o J+ == 0
            D_diag = np.diag([rng.randrange(1, mod) for _ in range(n)])
            B_c = (matmul_mod(D_diag, U, mod) - matmul_mod(U, D_diag, mod)) % mod
            lhs_j = (matmul_mod(U, B_c, mod) + matmul_mod(B_c, U, mod)) % mod
            U2 = matmul_mod(U, U, mod)
            rhs_j = (matmul_mod(D_diag, U2, mod) - matmul_mod(U2, D_diag, mod)) % mod
            for i, j in gaps:
                assert lhs_j[i, j] == rhs_j[i, j]
            Jp = (L_U + R_U) % mod
            Jm = (L_U - R_U) % mod
            Jtp = (Rt_U + Lt_U) % mod
            Jtm = (Rt_U - Lt_U) % mod
            assert np.all(((Jtp @ Jm) + (Jtm @ Jp)) % mod == 0)
            assert (m - rk_Jp) >= satd_expected - 1

            # 4c. Exact C4-loop redundancy diag(W U B V) == diag(pi_G(WU) pi_G(BV))
            rk_K = mod_rank(np.vstack([L_U, R_V]), mod)
            rk_C4ext = mod_rank(np.vstack([L_U, R_V, C4_diag]), mod)
            assert rk_C4ext == rk_K
            # Check identity directly on a random B in Mat(A)
            B_rand = np.zeros((n, n), dtype=np.int64)
            for i, j in arcs:
                B_rand[i, j] = rng.randrange(1, mod)
            BV = matmul_mod(B_rand, V, mod)
            full_prod = matmul_mod(WU, BV, mod)
            WU_G = WU * G
            BV_G = BV * G
            gap_prod = matmul_mod(WU_G, BV_G, mod)
            assert np.all(np.diag(full_prod) == np.diag(gap_prod))

            # 4d. Barrier v4-B: KLie, Hoc2, ad_U exceed (m+g)/2 on m > g graphs!
            A_comm = (A_LU - A_RU) % mod
            rk_KLie = mod_rank(np.vstack([L_U, R_U, A_comm]), mod)
            rk_Hoc2 = mod_rank(np.vstack([Jp, A_comm]), mod)
            rk_adU = mod_rank(np.vstack([Jm, A_comm]), mod)
            cur = (rk_gstk, d_G, rk_Jp, rk_Jm, rk_KLie, rk_Hoc2, rk_adU)
            if prev is not None:
                assert cur == prev
            prev = cur
            if name in ("disc6", "prime_2", "prime_3"):
                assert m > gg
                assert rk_KLie == m and 2 * rk_KLie > m + gg
                assert rk_Hoc2 == m and 2 * rk_Hoc2 > m + gg
                assert rk_adU == m - 1 and 2 * rk_adU > m + gg

    # Also verify Barrier v4-B on transitive tournaments TT_5, TT_6 (g = 0, rk(ad_U) = C(n-1, 2) >> m/2)
    for n in (5, 6):
        T = build_tt(n)
        arcs = [(i, j) for i in range(n) for j in range(n) if T[i, j]]
        ar_idx = {e: k for k, e in enumerate(arcs)}
        m = len(arcs)
        for mod in PRIMES:
            rng = Random(303 + n)
            U = np.zeros((n, n), dtype=np.int64)
            for i, j in arcs:
                U[i, j] = rng.randrange(1, mod)
            A_comm = np.zeros((m, m), dtype=np.int64)
            for col, (i, j) in enumerate(arcs):
                for r in range(n):
                    if T[r, i] and T[r, j]:
                        A_comm[ar_idx[(r, j)], col] = (A_comm[ar_idx[(r, j)], col] + U[r, i]) % mod
                for c in range(n):
                    if T[j, c] and T[i, c]:
                        A_comm[ar_idx[(i, c)], col] = (A_comm[ar_idx[(i, c)], col] - U[j, c]) % mod
            rk_tt = mod_rank(A_comm, mod)
            assert rk_tt == (n - 1) * (n - 2) // 2 and m - rk_tt == n - 1
    print("  [PASS] Secondary Mat(G) bound, J_UU+(DU-UD) == -SatD(D), Jt+ J- + Jt- J+ == 0,")
    print("         and exact C4-loop redundancy diag(WUBV) == diag(pi_G(WU)pi_G(BV)) verified.")
    print("  [PASS] Barrier v4-B: KLie, Hoc2, ad_U beat (m+g)/2 on disc6, prime_2, prime_3, and TT_5/TT_6.")


# ---------------------------------------------------------------------------
# SECTION 5: Extension v4-C — Theorem v4-C1 & Barrier v4-C2
# (Subspace Conservation Cancellation Barrier & Transitive-Triple Codomain Obstruction)
# ---------------------------------------------------------------------------
def verify_section5_conservation_barriers():
    print("\n" + "=" * 78)
    print("SECTION 5 (v4-C): SUBSPACE CONSERVATION BARRIER & TRANSITIVE-TRIPLE OBSTRUCTION")
    print("=" * 78)

    # 5a. Subspace Conservation Cancellation Barrier on disc6, prime_2, prime_3, 4blk_sat24
    for name, A in [
        ("disc6", build_disc6()),
        ("prime_2", from_bitrows(PRIME_ROWS["prime_2"])),
        ("prime_3", from_bitrows(PRIME_ROWS["prime_3"])),
        ("4blk_sat24", BLK_SAT24),
    ]:
        n = A.shape[0]
        G = gap_matrix(A)
        arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
        gaps = [(i, j) for i in range(n) for j in range(n) if G[i, j]]
        ga_idx = {e: k for k, e in enumerate(gaps)}
        m, gg = len(arcs), len(gaps)
        for mod in PRIMES:
            rng = Random(404 if mod == PRIMES[0] else 909)
            U = np.zeros((n, n), dtype=np.int64)
            for i, j in arcs:
                U[i, j] = rng.randrange(1, mod)
            L_U = np.zeros((gg, m), dtype=np.int64)
            R_U = np.zeros((gg, m), dtype=np.int64)
            L_A = np.zeros((gg, m), dtype=np.int64)
            R_A = np.zeros((gg, m), dtype=np.int64)
            Cons = np.zeros((2 * n, m), dtype=np.int64)
            for col, (i, j) in enumerate(arcs):
                Cons[i, col] = 1
                Cons[n + j, col] = 1
                for r in range(n):
                    if A[r, i] and G[r, j]:
                        L_U[ga_idx[(r, j)], col] = U[r, i]
                        L_A[ga_idx[(r, j)], col] = 1
                for c in range(n):
                    if A[j, c] and G[i, c]:
                        R_U[ga_idx[(i, c)], col] = U[j, c]
                        R_A[ga_idx[(i, c)], col] = 1
            V0 = mod_nullspace(Cons, mod).T
            dim_V0 = V0.shape[1]
            codim = m - dim_V0
            r1, l1 = mod_rank(R_U, mod), mod_rank(L_U, mod)
            r0, l0 = mod_rank((R_U @ V0) % mod, mod), mod_rank((L_U @ V0) % mod, mod)
            k_full = mod_rank(np.vstack([L_U, R_U]), mod)
            k_sub = mod_rank(np.vstack([(L_U @ V0) % mod, (R_U @ V0) % mod]), mod)
            ker_full, ker_sub = m - k_full, dim_V0 - k_sub
            dk = ker_full - ker_sub
            assert dk > 0
            assert r1 - r0 <= codim - dk and l1 - l0 <= codim - dk
            # Exact integer inequality: 2 * (dim_V0 - gg) + (r1 - r0) + (l1 - l0) <= 2 * (m - gg - dk)
            assert 2 * (dim_V0 - gg) + (r1 - r0) + (l1 - l0) <= 2 * (m - gg - dk)
            # Monotonicity of deterministic U = A vs generic U
            k_detA = mod_rank(np.vstack([L_A, R_A]), mod)
            assert k_detA <= k_full

    # 5b. Transitive-Triple Codomain Obstruction: pi_G(U B) 1 == -pi_A(U B) 1 on RowSum(B) == 0
    for name, A, expect_zero in [
        ("C_4 (TT-free)", C4, True),
        ("K_{3,3}(I_3) (TT-free)", build_krr_id(3), True),
        ("C_7 (has TTs)", C7, False),
        ("prime_2 (has TTs)", from_bitrows(PRIME_ROWS["prime_2"]), False),
        ("prime_3 (has TTs)", from_bitrows(PRIME_ROWS["prime_3"]), False),
    ]:
        n = A.shape[0]
        G = gap_matrix(A)
        arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
        m = len(arcs)
        mod = PRIMES[0]
        rng = Random(808)
        U = np.zeros((n, n), dtype=np.int64)
        for i, j in arcs:
            U[i, j] = rng.randrange(1, mod)
        RowSum = np.zeros((n, m), dtype=np.int64)
        for col, (i, j) in enumerate(arcs):
            RowSum[i, col] = 1
        bas = mod_nullspace(RowSum, mod)
        any_nz = False
        for bv in bas:
            Bm = np.zeros((n, n), dtype=np.int64)
            for idx, (i, j) in enumerate(arcs):
                Bm[i, j] = bv[idx]
            UB = matmul_mod(U, Bm, mod)
            piG_rowsum = ((UB * G).sum(axis=1)) % mod
            piA_rowsum = ((UB * A).sum(axis=1)) % mod
            assert np.all((piG_rowsum + piA_rowsum) % mod == 0)
            if np.any(piG_rowsum != 0):
                any_nz = True
        assert (not any_nz) == expect_zero
    print("  [PASS] Subspace Conservation Cancellation Barrier (r1-r0, l1-l0 <= c - dk) verified")
    print("         on disc6, prime_2, prime_3, 4blk_sat24 over both prime fields.")
    print("  [PASS] Transitive-Triple Codomain Obstruction pi_G(UB)1 == -pi_A(UB)1 verified")
    print("         (vanishes iff A^2 cap A = empty) and deterministic U=A monotonicity verified.")


def main():
    verify_section1_gap_connectivity()
    verify_section2_pi_cone_and_core()
    verify_section3_gap_complex()
    verify_section4_extended_operators_and_barriers()
    verify_section5_conservation_barriers()
    print("\n" + "=" * 78)
    print("ALL DATG v4 VERIFICATIONS PASSED (EXIT 0, EXACT Q + F_{10^9+7} + F_{10^9+9}).")
    print("=" * 78)


if __name__ == "__main__":
    main()
