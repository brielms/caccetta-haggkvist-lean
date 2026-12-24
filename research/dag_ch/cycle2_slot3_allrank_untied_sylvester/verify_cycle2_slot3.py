#!/usr/bin/env python3
"""
Standalone deterministic verifier for Cycle 2 Slot 3:
  Gate 1 + Gate 3 Unified — All-Rank Untied (X, Y) Sylvester Injectivity,
  Single-Scalar Detuning (I + B, I + tB), Bivariate Tensor Laplace / B-Hall,
  and Non-Eulerian Generic-Subspace Sylvester M-EQC2 (G3-C1).

100% Python stdlib, exact int / Fraction / modular Gaussian elimination
over F_1000003 and F_1000033.
Run with: python -B -W error verify_cycle2_slot3.py
"""

from collections import deque
from fractions import Fraction
import random
import sys

P1 = 1000003
P2 = 1000033


# =============================================================================
# Core Linear Algebra & Graph Primitives
# =============================================================================

def rank_mod(rows, mod=P1):
    """Exact rank of a sparse matrix given as a list of dict[col -> val] mod p."""
    pivots = {}
    for r in rows:
        row = {c: v % mod for c, v in r.items() if v % mod != 0}
        while row:
            c = min(row)
            v = row[c]
            if c in pivots:
                pr = pivots[c]
                for pc, pv in pr.items():
                    nv = (row.get(pc, 0) - v * pv) % mod
                    if nv:
                        row[pc] = nv
                    elif pc in row:
                        del row[pc]
            else:
                inv = pow(v, mod - 2, mod)
                pivots[c] = {k: (val * inv) % mod for k, val in row.items()}
                break
    return len(pivots)


def nullspace_basis_mod(rows, ncols, mod=P1):
    """Exact right nullspace basis of sparse rows (ncols columns) mod p."""
    pivots = {}
    for r in rows:
        row = {c: v % mod for c, v in r.items() if v % mod != 0}
        while row:
            c = min(row)
            v = row[c]
            if c in pivots:
                pr = pivots[c]
                for pc, pv in pr.items():
                    nv = (row.get(pc, 0) - v * pv) % mod
                    if nv:
                        row[pc] = nv
                    elif pc in row:
                        del row[pc]
            else:
                inv = pow(v, mod - 2, mod)
                pivots[c] = {k: (val * inv) % mod for k, val in row.items()}
                break
    free_cols = [c for c in range(ncols) if c not in pivots]
    basis = []
    piv_cols_desc = sorted(pivots.keys(), reverse=True)
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for c in piv_cols_desc:
            s = 0
            for pc, pv in pivots[c].items():
                if pc != c:
                    s = (s + pv * vec[pc]) % mod
            vec[c] = (-s) % mod
        basis.append(vec)
    return basis


def dense_rank_mod(mat, mod=P1):
    rows = [{j: val for j, val in enumerate(row) if val % mod != 0} for row in mat]
    return rank_mod(rows, mod=mod)


def dense_mul_mod(A, B, mod=P1):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(m):
                    oi[j] = (oi[j] + a * Bt[j]) % mod
    return out


def dense_inv_mod(mat, mod=P1):
    n = len(mat)
    aug = [[mat[i][j] % mod for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Matrix is singular"
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col], mod - 2, mod)
        aug[col] = [(v * inv) % mod for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [(aug[r][j] - fac * aug[col][j]) % mod for j in range(2 * n)]
    return [row[n:] for row in aug]


def girth(n, arcs):
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        q = deque()
        for v in adj[s]:
            dist[v] = 1
            q.append(v)
        while q:
            u = q.popleft()
            if dist[u] >= best:
                break
            for v in adj[u]:
                if v == s:
                    best = min(best, dist[u] + 1)
                elif dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
    return best


def is_eulerian(n, arcs):
    dp = [0] * n
    dm = [0] * n
    for u, v in arcs:
        dp[u] += 1
        dm[v] += 1
    return dp == dm


def is_qfree2(arcs):
    aset = set(arcs)
    return all(u != v and (v, u) not in aset for u, v in aset)


def max_bipartite_matching(nL, nR, adj):
    pairU = [-1] * nL
    pairV = [-1] * nR
    dist = [0] * nL
    INF = 10**9

    def bfs():
        q = deque()
        found = False
        for u in range(nL):
            if pairU[u] == -1:
                dist[u] = 0
                q.append(u)
            else:
                dist[u] = INF
        while q:
            u = q.popleft()
            for v in adj[u]:
                pu = pairV[v]
                if pu == -1:
                    found = True
                elif dist[pu] == INF:
                    dist[pu] = dist[u] + 1
                    q.append(pu)
        return found

    def dfs(u):
        for v in adj[u]:
            pu = pairV[v]
            if pu == -1 or (dist[pu] == dist[u] + 1 and dfs(pu)):
                pairU[u] = v
                pairV[v] = u
                return True
        dist[u] = INF
        return False

    res = 0
    while bfs():
        for u in range(nL):
            if pairU[u] == -1 and dfs(u):
                res += 1
    return res


def max_cycle_cover_matching(n, arcs):
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
    return max_bipartite_matching(n, n, adj)


def dinic_maxflow(n_nodes, adj, s, t):
    flow = 0
    INF = 10**9
    while True:
        level = [-1] * n_nodes
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        it = [0] * n_nodes

        def dfs(u, pushed):
            if u == t:
                return pushed
            while it[u] < len(adj[u]):
                edge = adj[u][it[u]]
                v, cap, rev = edge
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, min(pushed, cap))
                    if tr > 0:
                        edge[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(s, INF)
            if pushed == 0:
                break
            flow += pushed
    return flow


def add_flow_edge(adj, u, v, cap):
    adj[u].append([v, cap, len(adj[v])])
    adj[v].append([u, 0, len(adj[u]) - 1])


# =============================================================================
# Sylvester & Commutant Solvers
# =============================================================================

def sylvester_nu(n, arcs, mode="untied", diagX=True, diagY=True, seed=42, mod=P1):
    """
    Compute nullity of Phi(P, Q) = P Y + X Q on F^A x F^A -> F^{H2}.
    mode:
      'untied'   : independent generic X, Y
      'tied'     : X = Y
      't_scaled' : X = diagX + B, Y = diagY + t * B (single scalar t != 1)
    """
    alist = sorted(set(arcs))
    m = len(alist)
    if m == 0:
        return 0
    aidx = {e: i for i, e in enumerate(alist)}
    out_n = {i: [] for i in range(n)}
    in_n = {i: [] for i in range(n)}
    for u, v in alist:
        out_n[u].append(v)
        in_n[v].append(u)
    rng = random.Random(seed)
    X = {e: rng.randrange(1, mod) for e in alist}
    if mode == "untied":
        Y = {e: rng.randrange(1, mod) for e in alist}
    elif mode == "tied":
        Y = dict(X)
    elif mode == "t_scaled":
        t = rng.randrange(2, mod)
        Y = {e: (t * v) % mod for e, v in X.items()}
    else:
        raise ValueError(mode)
    if diagX:
        for i in range(n):
            X[(i, i)] = 1
    if diagY:
        for i in range(n):
            Y[(i, i)] = 1
    rows = []
    for i in range(n):
        for j in range(n):
            row = {}
            for k in out_n[i]:
                if (k, j) in Y:
                    c = aidx[(i, k)]
                    row[c] = (row.get(c, 0) + Y[(k, j)]) % mod
            for k in in_n[j]:
                if (i, k) in X:
                    c = m + aidx[(k, j)]
                    row[c] = (row.get(c, 0) + X[(i, k)]) % mod
            row = {k: v for k, v in row.items() if v != 0}
            if row:
                rows.append(row)
    return 2 * m - rank_mod(rows, mod=mod)


def commutant_nu(n, arcs, mode="t_scaled", seed=42, mod=P1):
    """Compute nullity of P -> B_X P - P B_Y on F^A -> F^{A^2}."""
    alist = sorted(set(arcs))
    m = len(alist)
    if m == 0:
        return 0
    aidx = {e: i for i, e in enumerate(alist)}
    out_n = {i: [] for i in range(n)}
    in_n = {i: [] for i in range(n)}
    for u, v in alist:
        out_n[u].append(v)
        in_n[v].append(u)
    rng = random.Random(seed)
    BX = {e: rng.randrange(1, mod) for e in alist}
    if mode == "t_scaled":
        t = rng.randrange(2, mod)
        BY = {e: (t * v) % mod for e, v in BX.items()}
    elif mode == "untied":
        BY = {e: rng.randrange(1, mod) for e in alist}
    else:
        raise ValueError(mode)
    rows = []
    for i in range(n):
        for j in range(n):
            row = {}
            for k in out_n[i]:
                if (k, j) in BY:
                    c = aidx[(i, k)]
                    row[c] = (row.get(c, 0) + BY[(k, j)]) % mod
            for k in in_n[j]:
                if (i, k) in BX:
                    c = aidx[(k, j)]
                    row[c] = (row.get(c, 0) - BX[(i, k)]) % mod
            row = {k: v for k, v in row.items() if v != 0}
            if row:
                rows.append(row)
    return m - rank_mod(rows, mod=mod)


def g3c1_nu(n, arcs, mode="untied", seed=42, mod=P1):
    """Compute nullity of Generic-Subspace Sylvester map Phi_V : V_P + V_Q -> F^{H2}."""
    alist = sorted(set(arcs))
    if not alist:
        return 0
    dp = [0] * n
    dm = [0] * n
    out_n = {i: [] for i in range(n)}
    in_n = {i: [] for i in range(n)}
    for u, v in alist:
        dp[u] += 1
        dm[v] += 1
        out_n[u].append(v)
        in_n[v].append(u)
    mv = [min(dp[i], dm[i]) for i in range(n)]
    dim_in = 2 * sum(mv)
    if dim_in == 0:
        return 0
    rng = random.Random(seed)
    B = {e: rng.randrange(1, mod) for e in alist}
    X = dict(B)
    if mode == "untied":
        Y = {e: rng.randrange(1, mod) for e in alist}
    elif mode == "tied":
        Y = dict(B)
    elif mode == "t_scaled":
        t = rng.randrange(2, mod)
        Y = {e: (t * v) % mod for e, v in B.items()}
    else:
        raise ValueError(mode)
    for i in range(n):
        X[(i, i)] = 1
        Y[(i, i)] = 1
    p_off = {}
    q_off = {}
    cur = 0
    for v in range(n):
        p_off[v] = cur
        cur += mv[v]
    for u in range(n):
        q_off[u] = cur
        cur += mv[u]
    cP = {v: {u: [rng.randrange(1, mod) for _ in range(mv[v])] for u in in_n[v]} for v in range(n)}
    cQ = {u: {v: [rng.randrange(1, mod) for _ in range(mv[u])] for v in out_n[u]} for u in range(n)}
    rows = []
    for i in range(n):
        for j in range(n):
            row = {}
            for k in out_n[i]:
                if (k, j) in Y and mv[k] > 0:
                    ykj = Y[(k, j)]
                    base = p_off[k]
                    for a in range(mv[k]):
                        c = base + a
                        row[c] = (row.get(c, 0) + cP[k][i][a] * ykj) % mod
            for k in in_n[j]:
                if (i, k) in X and mv[k] > 0:
                    xik = X[(i, k)]
                    base = q_off[k]
                    for b in range(mv[k]):
                        c = base + b
                        row[c] = (row.get(c, 0) + xik * cQ[k][j][b]) % mod
            row = {k: v for k, v in row.items() if v != 0}
            if row:
                rows.append(row)
    return dim_in - rank_mod(rows, mod=mod)


def matroid_union_meqc2(n, arcs):
    """Exact max-flow value = rank(M_P^(m) v M_Q^(m)) and target 2 * sum(m_v)."""
    alist = sorted(set(arcs))
    m = len(alist)
    dp = [0] * n
    dm = [0] * n
    out_n = {i: [] for i in range(n)}
    in_n = {i: [] for i in range(n)}
    for u, v in alist:
        dp[u] += 1
        dm[v] += 1
        out_n[u].append(v)
        in_n[v].append(u)
    mv = [min(dp[i], dm[i]) for i in range(n)]
    target = 2 * sum(mv)
    if target == 0:
        return 0, 0
    h2 = set(alist)
    for u, v in alist:
        for w in out_n[v]:
            h2.add((u, w))
    h2_list = sorted(h2)
    h2_idx = {p: i for i, p in enumerate(h2_list)}
    S = 0
    T = 1
    off_uP = 2
    off_wQ = 2 + n
    off_aP = 2 + 2 * n
    off_aQ = 2 + 2 * n + m
    off_h2 = 2 + 2 * n + 2 * m
    N = off_h2 + len(h2_list)
    adj = [[] for _ in range(N)]
    for u in range(n):
        if mv[u] > 0:
            add_flow_edge(adj, S, off_uP + u, mv[u])
            add_flow_edge(adj, S, off_wQ + u, mv[u])
    for idx, (u, v) in enumerate(alist):
        if mv[u] > 0:
            add_flow_edge(adj, off_uP + u, off_aP + idx, 1)
            for w in set([v] + out_n[v]):
                add_flow_edge(adj, off_aP + idx, off_h2 + h2_idx[(u, w)], 1)
        if mv[v] > 0:
            add_flow_edge(adj, off_wQ + v, off_aQ + idx, 1)
            for x in set([u] + in_n[u]):
                add_flow_edge(adj, off_aQ + idx, off_h2 + h2_idx[(x, v)], 1)
    for j in range(len(h2_list)):
        add_flow_edge(adj, off_h2 + j, T, 1)
    fl = dinic_maxflow(N, adj, S, T)
    return fl, target


# =============================================================================
# Benchmark Graph Builders
# =============================================================================

def build_gk6(k):
    groups = [
        list(range(0, k)),
        [k],
        list(range(k + 1, 2 * k + 1)),
        [2 * k + 1],
        list(range(2 * k + 2, 3 * k + 2)),
        [3 * k + 2],
    ]
    arcs = [(u, v) for g in range(6) for u in groups[g] for v in groups[(g + 1) % 6]]
    return 3 * k + 3, arcs


def build_obs1_8():
    return 8, [
        (0, 1), (0, 3), (1, 2), (1, 6), (1, 7), (2, 0), (2, 5), (3, 4),
        (4, 0), (4, 1), (5, 1), (5, 4), (6, 2), (6, 5), (7, 6),
    ]


def build_obs1_12():
    return 12, [
        (0, 11), (1, 9), (2, 7), (3, 4), (3, 10), (4, 1), (4, 2), (5, 3),
        (5, 4), (6, 3), (6, 5), (7, 0), (7, 11), (8, 6), (9, 11), (10, 7),
        (11, 5), (11, 6), (11, 8),
    ]


def build_d21(k, h):
    sz = k + 2
    arcs = []
    for a in range(h):
        E = a * sz
        L = a * sz + k + 1
        for r in range(1, k + 1):
            F = a * sz + r
            arcs.append((E, F))
            arcs.append((F, L))
        for s in range(1, k + 1):
            b = (a + s) % h
            for x in range(sz):
                for y in range(sz):
                    if x == 0 and y == k + 1:
                        continue
                    arcs.append((a * sz + x, b * sz + y))
    return h * sz, arcs


def build_W3_2():
    arcs = []
    for r in range(2):
        c = [5 * r, 5 * r + 1, 5 * r + 2]
        k = [5 * r + 3, 5 * r + 4]
        nc = [5 * ((r + 1) % 2), 5 * ((r + 1) % 2) + 1, 5 * ((r + 1) % 2) + 2]
        for i in range(3):
            arcs.append((c[i], c[(i + 1) % 3]))
        for u in c:
            for v in k:
                arcs.append((u, v))
        for u in k:
            for v in nc:
                arcs.append((u, v))
    return 10, arcs


def build_zero_diag_obs_28():
    arcs = []
    T = [0, 1, 2]
    OS = [3, 4]
    Xext = [5, 6]
    IT = [7, 8, 9, 10]
    S = [7, 11, 12, 13, 14, 15]
    B = list(range(19, 28))
    for u in IT:
        for v in T:
            arcs.append((u, v))
    for u in T:
        for v in OS + Xext:
            arcs.append((u, v))
    for u in S:
        for v in OS:
            arcs.append((u, v))
    s5 = [11, 12, 13, 14, 15]
    for idx in range(5):
        arcs.append((s5[idx], s5[(idx + 1) % 5]))
    arcs.extend([(11, 7), (12, 7)])
    for u in [8, 9, 10]:
        for v in S:
            arcs.append((u, v))
    arcs.extend([(13, 16), (14, 17), (15, 18)])
    ring = [3, 4, 5, 6, 16, 17, 18]
    for idx in range(len(ring)):
        arcs.append((ring[idx], ring[(idx + 1) % len(ring)]))
    for v in B:
        arcs.append((3, v))
        arcs.append((4, v))
    for v in B[0:3]:
        arcs.append((5, v))
    for v in B[3:6]:
        arcs.append((6, v))
    arcs.extend([(16, B[6]), (17, B[7]), (18, B[8])])
    for idx in range(9):
        arcs.append((B[idx], B[(idx + 1) % 9]))
    for u in B:
        for v in [8, 9, 10]:
            arcs.append((u, v))
    return 28, arcs


def build_zero_diag_obs_37():
    arcs = []
    T = [0, 1, 2]
    OS = [3, 4]
    Xext = [5, 6]
    IT = [7, 8, 9, 10]
    S = [7, 11, 12, 13, 14, 15]
    B1 = list(range(19, 28))
    B2 = list(range(28, 37))
    for u in IT:
        for v in T:
            arcs.append((u, v))
    for u in T:
        for v in OS + Xext:
            arcs.append((u, v))
    for u in S:
        for v in OS:
            arcs.append((u, v))
    s5 = [11, 12, 13, 14, 15]
    for idx in range(5):
        arcs.append((s5[idx], s5[(idx + 1) % 5]))
    arcs.extend([(11, 7), (12, 7)])
    for u in [8, 9, 10]:
        for v in S:
            arcs.append((u, v))
    arcs.extend([(13, 16), (14, 17), (15, 18)])
    ring = [3, 4, 5, 6, 16, 17, 18]
    for idx in range(len(ring)):
        arcs.append((ring[idx], ring[(idx + 1) % len(ring)]))
    for v in B1:
        arcs.append((3, v))
        arcs.append((4, v))
    for v in B1[0:3]:
        arcs.append((5, v))
    for v in B1[3:6]:
        arcs.append((6, v))
    arcs.extend([(16, B1[6]), (17, B1[7]), (18, B1[8])])
    for idx in range(9):
        arcs.append((B1[idx], B1[(idx + 1) % 9]))
    for idx in range(9):
        for sh in (0, 1, 2):
            arcs.append((B1[idx], B2[(idx + sh) % 9]))
    for idx in range(9):
        arcs.append((B2[idx], B2[(idx + 1) % 9]))
    for u in B2:
        for v in [8, 9, 10]:
            arcs.append((u, v))
    return 37, arcs


def build_balancing_lift(nB, arcsB, q=2):
    dp = [0] * nB
    dm = [0] * nB
    for u, v in arcsB:
        dp[u] += 1
        dm[v] += 1
    pos = []
    neg = []
    for i in range(nB):
        if dp[i] > dm[i]:
            pos.extend([i] * (dp[i] - dm[i]))
        elif dm[i] > dp[i]:
            neg.extend([i] * (dm[i] - dp[i]))
    k = len(pos)
    M = k + 1
    h = q * M + 1
    holes = list(zip(pos, neg))
    arcs = []
    for a in range(h):
        for u, v in arcsB:
            arcs.append((a * nB + u, a * nB + v))
        for s in range(1, M + 1):
            b = (a + s) % h
            for u in range(nB):
                for v in range(nB):
                    if s <= k and (u, v) == holes[s - 1]:
                        continue
                    arcs.append((a * nB + u, b * nB + v))
    return h * nB, arcs


def build_jordan_15v():
    V0 = [0, 1]
    V1 = [2, 3, 4, 5, 6]
    V2 = [7, 8, 9]
    V3 = [10, 11, 12, 13, 14]
    arcs = []
    for u in V0:
        for v in V1:
            arcs.append((u, v))
    arcs.extend([
        (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 7), (5, 9), (6, 8), (6, 9),
        (7, 10), (7, 11), (7, 12), (7, 13), (8, 10), (8, 11), (8, 14), (9, 12), (9, 13), (9, 14),
    ])
    for u in V3:
        for v in V0:
            arcs.append((u, v))
    return 15, arcs


def build_jordan_32v():
    V = [
        [0], list(range(1, 7)), list(range(7, 10)), list(range(10, 16)),
        [16], list(range(17, 23)), list(range(23, 26)), list(range(26, 32)),
    ]
    arcs = []
    for v in V[1]:
        arcs.append((0, v))
    for i in range(6):
        arcs.append((V[1][i], V[2][i % 3]))
    for i in range(6):
        arcs.append((V[2][i % 3], V[3][i]))
    for u in V[3]:
        arcs.append((u, 16))
    for v in V[5]:
        arcs.append((16, v))
    for i in range(6):
        arcs.append((V[5][i], V[6][i % 3]))
    for i in range(6):
        arcs.append((V[6][i % 3], V[7][i]))
    for u in V[7]:
        arcs.append((u, 0))
    return 32, arcs


def random_eulerian_digraph(rng, n, allow_digons=False, triangle_free=False):
    arcs = set()
    min_L = 2 if allow_digons else (4 if triangle_free else 3)
    for _ in range(rng.randint(2, 2 * n)):
        L = rng.randint(min_L, min(n, 6))
        vs = rng.sample(range(n), L)
        cyc = [(vs[i], vs[(i + 1) % L]) for i in range(L)]
        if any(e in arcs for e in cyc):
            continue
        if not allow_digons and any((v, u) in arcs for u, v in cyc):
            continue
        if triangle_free:
            cand = arcs | set(cyc)
            out_s = [set() for _ in range(n)]
            for u, v in cand:
                out_s[u].add(v)
            bad = False
            for u, v in cand:
                if u in out_s[v] or (out_s[u] & out_s[v]):
                    bad = True
                    break
            if bad:
                continue
        arcs.update(cyc)
    if not arcs:
        return 0, []
    active = sorted({u for u, v in arcs} | {v for u, v in arcs})
    mp = {v: i for i, v in enumerate(active)}
    am = [(mp[u], mp[v]) for u, v in arcs]
    return len(active), am


# =============================================================================
# Verification Checks 1..10
# =============================================================================

def check_1_prop_d1_and_ufd_polynomiality():
    print("[Check 1] Prop D1 (G_k^(6) rank-6 tied vs untied/t-scaled nu=0) & UFD polynomiality...")
    for k in range(1, 6):
        n, arcs = build_gk6(k)
        assert is_eulerian(n, arcs)
        assert girth(n, arcs) == 6
        for mod in (P1, P2):
            # Verify tied Z_tied = I - X^{-1} has exact rank 6 and valid supports
            rng = random.Random(100 + k + mod)
            X = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for u, v in arcs:
                X[u][v] = rng.randrange(1, mod)
            Xinv = dense_inv_mod(X, mod=mod)
            Z_tied = [
                [((1 if i == j else 0) - Xinv[i][j]) % mod for j in range(n)]
                for i in range(n)
            ]
            assert dense_rank_mod(Z_tied, mod=mod) == 6
            # Verify XZ_tied and Z_tied X supported on A
            aset = set(arcs)
            XZ = dense_mul_mod(X, Z_tied, mod=mod)
            ZX = dense_mul_mod(Z_tied, X, mod=mod)
            for i in range(n):
                for j in range(n):
                    if (i, j) not in aset:
                        assert XZ[i][j] == 0 and ZX[i][j] == 0
            assert sylvester_nu(n, arcs, "tied", seed=k + 1, mod=mod) >= 1
            assert sylvester_nu(n, arcs, "untied", seed=k + 1, mod=mod) == 0
            assert sylvester_nu(n, arcs, "t_scaled", seed=k + 1, mod=mod) == 0

    # Verify explicit exact polynomial kernel Z in Z[X, Y] on K_3^<-> (3v, 6 arcs):
    # Z_{01} = y20*(y21*y12 - x12*x21), Z_{02} = -y10*(y21*y12 - x12*x21),
    # Z_{12} = x10*y20*y12 - x12*x20*y10, Z_{21} = x10*x21*y20 - x20*y10*y21,
    # Z_{10} = Z_{20} = Z_{00} = 0, Z_{11} = -x10*Z01 - x12*Z21, Z_{22} = -x20*Z02 - x21*Z12.
    rng = random.Random(77)
    for _ in range(20):
        x01, x02, x10, x12, x20, x21 = [rng.randrange(1, P1) for _ in range(6)]
        y01, y02, y10, y12, y20, y21 = [rng.randrange(1, P1) for _ in range(6)]
        X = [[1, x01, x02], [x10, 1, x12], [x20, x21, 1]]
        Y = [[1, y01, y02], [y10, 1, y12], [y20, y21, 1]]
        det2 = (y21 * y12 - x12 * x21) % P1
        z01 = (y20 * det2) % P1
        z02 = (-y10 * det2) % P1
        z12 = (x10 * y20 * y12 - x12 * x20 * y10) % P1
        z21 = (x10 * x21 * y20 - x20 * y10 * y21) % P1
        z11 = (-x10 * z01 - x12 * z21) % P1
        z22 = (-x20 * z02 - x21 * z12) % P1
        Z = [[0, z01, z02], [0, z11, z12], [0, z21, z22]]
        XZ = dense_mul_mod(X, Z, mod=P1)
        ZY = dense_mul_mod(Z, Y, mod=P1)
        for i in range(3):
            assert XZ[i][i] == 0 and ZY[i][i] == 0
    print("  PASS: G_k^(6) (k=1..5) exact rank-6 tied vs untied/t-scaled nu=0 (F_1000003 & F_1000033); K_3^<-> polynomial Z verified.")


def check_2_prop_3a_o1_zero_diag_y():
    print("[Check 2] Prop 3A-O1 (28v QFree(2) & 37v girth-5 QFree(4) cycle-coverable obstructions to Y=B_Y)...")
    for label, (n, arcs), exp_girth in [
        ("28v_QFree2", build_zero_diag_obs_28(), 4),
        ("37v_QFree4", build_zero_diag_obs_37(), 5),
    ]:
        assert is_eulerian(n, arcs), f"{label} not Eulerian"
        assert is_qfree2(arcs), f"{label} not QFree(2)"
        g = girth(n, arcs)
        assert g == exp_girth, f"{label} girth={g} != {exp_girth}"
        mm = max_cycle_cover_matching(n, arcs)
        assert mm == n, f"{label} mm={mm} != {n}"
        for mod in (P1, P2):
            assert sylvester_nu(n, arcs, "untied", diagX=True, diagY=False, seed=11, mod=mod) == 1
            assert sylvester_nu(n, arcs, "untied", diagX=True, diagY=True, seed=11, mod=mod) == 0
            assert sylvester_nu(n, arcs, "t_scaled", diagX=True, diagY=True, seed=11, mod=mod) == 0
            # Verify explicit rank-1 kernel W = u v^T on S x T for (X, B_Y)!
            rng = random.Random(11)
            alist = sorted(set(arcs))
            X_d = {e: rng.randrange(1, mod) for e in alist}
            Y_d = {e: rng.randrange(1, mod) for e in alist}
            for i in range(n):
                X_d[(i, i)] = 1
            S = [7, 11, 12, 13, 14, 15]
            T = [0, 1, 2]
            # u in ker X[{11..15}, S], v in ker_L B_Y[T, {5, 6}]
            rows_u = [{idx: X_d.get((r, c), 0) for idx, c in enumerate(S)} for r in [11, 12, 13, 14, 15]]
            bu = nullspace_basis_mod(rows_u, len(S), mod=mod)
            assert len(bu) == 1
            rows_v = [{idx: Y_d.get((c, r), 0) for idx, c in enumerate(T)} for r in [5, 6]]
            bv = nullspace_basis_mod(rows_v, len(T), mod=mod)
            assert len(bv) == 1
            u_vec = [0] * n
            for idx, v in enumerate(S):
                u_vec[v] = bu[0][idx]
            v_vec = [0] * n
            for idx, v in enumerate(T):
                v_vec[v] = bv[0][idx]
            W = [[(u_vec[i] * v_vec[j]) % mod for j in range(n)] for i in range(n)]
            assert dense_rank_mod(W, mod=mod) == 1
            Xmat = [[X_d.get((i, j), 0) for j in range(n)] for i in range(n)]
            BYmat = [[Y_d.get((i, j), 0) for j in range(n)] for i in range(n)]
            XW = dense_mul_mod(Xmat, W, mod=mod)
            WBY = dense_mul_mod(W, BYmat, mod=mod)
            aset = set(alist)
            for i in range(n):
                for j in range(n):
                    if (i, j) not in aset:
                        assert XW[i][j] == 0 and WBY[i][j] == 0
    print("  PASS: 28v (girth 4, mm=28/28) and 37v (girth 5 QFree(4), mm=37/37) rank-1 (X, B_Y) kernels & nu(X, Y)=0 verified (both primes).")


def check_3_thm_3a_2_triangle_free_and_commutant():
    print("[Check 3] Thm 3A-2 (Triangle-free Eulerian closure, rk(B^2)=rk(B), arbitrary Jordan blocks, & 8v non-Eulerian witness)...")
    # 3a. rk(B^2) == rk(B) triangle-free Eulerian families
    c4_2424 = [(u, v) for g in range(4) for u in [[0, 1], [2, 3, 4, 5], [6, 7], [8, 9, 10, 11]][g]
               for v in [[0, 1], [2, 3, 4, 5], [6, 7], [8, 9, 10, 11]][(g + 1) % 4]]
    c5_k2 = [(2 * a + x, 2 * ((a + 1) % 5) + y) for a in range(5) for x in range(2) for y in range(2)]
    c3_k3 = [(3 * a + x, 3 * ((a + 1) % 3) + y) for a in range(3) for x in range(3) for y in range(3)]
    for name, (n, arcs), exp_rk in [
        ("G3_6", build_gk6(3), 6),
        ("G5_6", build_gk6(5), 6),
        ("C4[2,4,2,4]", (12, c4_2424), 8),
        ("C5[K2]", (10, c5_k2), 10),
        ("C3[K3]", (9, c3_k3), 9),
    ]:
        assert is_eulerian(n, arcs) and is_qfree2(arcs)
        # Verify triangle-free: A cap A^2 == empty
        aset = set(arcs)
        out_s = [set() for _ in range(n)]
        for u, v in arcs:
            out_s[u].add(v)
        for u, v in arcs:
            assert not (out_s[u] & out_s[v]), f"{name} not triangle-free"
        rng = random.Random(42)
        B = [[0] * n for _ in range(n)]
        for u, v in arcs:
            B[u][v] = rng.randrange(1, P1)
        B2 = dense_mul_mod(B, B, mod=P1)
        r1 = dense_rank_mod(B, mod=P1)
        r2 = dense_rank_mod(B2, mod=P1)
        assert r1 == r2 == exp_rk, f"{name}: r1={r1}, r2={r2}, exp={exp_rk}"
        for mod in (P1, P2):
            assert commutant_nu(n, arcs, "t_scaled", seed=7, mod=mod) == 0
            assert sylvester_nu(n, arcs, "t_scaled", seed=7, mod=mod) == 0

    # 3b. Arbitrary Jordan-block Eulerian graphs (rk(B^3) < rk(B^2) < rk(B))
    n15, a15 = build_jordan_15v()
    assert is_eulerian(n15, a15)
    rng = random.Random(99)
    B15 = [[0] * n15 for _ in range(n15)]
    for u, v in a15:
        B15[u][v] = rng.randrange(1, P1)
    B15_2 = dense_mul_mod(B15, B15, mod=P1)
    B15_3 = dense_mul_mod(B15_2, B15, mod=P1)
    assert (dense_rank_mod(B15), dense_rank_mod(B15_2), dense_rank_mod(B15_3)) == (10, 9, 8)
    for mod in (P1, P2):
        assert commutant_nu(n15, a15, "t_scaled", seed=13, mod=mod) == 0
        assert commutant_nu(n15, a15, "untied", seed=13, mod=mod) == 0
    n32, a32 = build_jordan_32v()
    assert is_eulerian(n32, a32)
    assert commutant_nu(n32, a32, "t_scaled", seed=13, mod=P1) == 0
    assert sylvester_nu(n32, a32, "t_scaled", seed=13, mod=P1) == 0

    # 100 random Eulerian digraphs (allowing digons & triangles)
    rng = random.Random(2026)
    cnt = 0
    for trial in range(120):
        n, arcs = random_eulerian_digraph(rng, rng.randint(5, 11), allow_digons=True, triangle_free=False)
        if n == 0:
            continue
        assert commutant_nu(n, arcs, "t_scaled", seed=trial + 1, mod=P1) == 0
        assert commutant_nu(n, arcs, "untied", seed=trial + 1, mod=P1) == 0
        cnt += 1
        if cnt == 100:
            break
    assert cnt == 100

    # 3c. 8-vertex non-Eulerian sharpness witness NE_D1_chain_8v (exact rank-2 nilpotent M=J_2!)
    arcs_ne = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7), (7, 0)]
    assert not is_eulerian(8, arcs_ne)
    for mod in (P1, P2):
        assert commutant_nu(8, arcs_ne, "t_scaled", seed=5, mod=mod) == 1
        assert commutant_nu(8, arcs_ne, "untied", seed=5, mod=mod) == 1
    print("  PASS: Triangle-free rk(B^2)=rk(B) closure, 15v (10,9,8) & 32v Jordan chains, 100 random Eulerian, & 8v non-Eulerian witness verified.")


def check_4_single_scalar_detuning_sweep():
    print("[Check 4] Conj 3A-C1 (Single-scalar detuning X=I+B, Y=I+tB across benchmarks + 729 4v + 1024 5v G3-C1)...")
    c5_12 = [(i, (i + 1) % 5) for i in range(5)] + [(i, (i + 2) % 5) for i in range(5)]
    t7 = [(i, (i + s) % 7) for i in range(7) for s in (1, 2, 4)]
    c7_123 = [(i, (i + s) % 7) for i in range(7) for s in (1, 2, 3)]
    t11 = [(i, (i + s) % 11) for i in range(11) for s in (1, 3, 4, 5, 9)]
    c3_c3 = [(3 * a + x, 3 * a + (x + 1) % 3) for a in range(3) for x in range(3)] + [
        (3 * a + x, 3 * ((a + 1) % 3) + y) for a in range(3) for x in range(3) for y in range(3)
    ]
    c3_c5 = [(5 * a + x, 5 * a + (x + 1) % 5) for a in range(3) for x in range(5)] + [
        (5 * a + x, 5 * a + (x + 2) % 5) for a in range(3) for x in range(5)
    ] + [(5 * a + x, 5 * ((a + 1) % 3) + y) for a in range(3) for x in range(5) for y in range(5)]
    c512_k2 = [(2 * a + x, 2 * ((a + s) % 5) + y) for a in range(5) for s in (1, 2) for x in range(2) for y in range(2)]
    benchmarks = [
        ("C5_12", (5, c5_12)),
        ("T7", (7, t7)),
        ("C7_123", (7, c7_123)),
        ("T11", (11, t11)),
        ("Obs1_8v", build_obs1_8()),
        ("Obs1_12v", build_obs1_12()),
        ("W3_2", build_W3_2()),
        ("D21_1_7", build_d21(1, 7)),
        ("D21_2_9", build_d21(2, 9)),
        ("C3_C3", (9, c3_c3)),
        ("C3_C5_12", (15, c3_c5)),
        ("C512_K2", (10, c512_k2)),
        ("Lift_TT3", build_balancing_lift(3, [(0, 1), (1, 2), (0, 2)], q=2)),
        ("G4_6", build_gk6(4)),
    ]
    for name, (n, arcs) in benchmarks:
        for mod in (P1, P2):
            assert sylvester_nu(n, arcs, "t_scaled", seed=42, mod=mod) == 0, f"{name} failed mod {mod}"

    # 100 random Eulerian QFree(2)
    rng = random.Random(31415)
    cnt = 0
    for trial in range(150):
        n, arcs = random_eulerian_digraph(rng, rng.randint(5, 10), allow_digons=False, triangle_free=False)
        if n == 0:
            continue
        assert sylvester_nu(n, arcs, "t_scaled", seed=trial + 1, mod=P1) == 0
        cnt += 1
        if cnt == 100:
            break
    assert cnt == 100

    # ALL 729 labeled 4v oriented graphs on G3-C1 with (I+B, I+tB)
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for code in range(3**6):
        x = code
        arcs = []
        for i, j in pairs4:
            r = x % 3
            x //= 3
            if r == 1:
                arcs.append((i, j))
            elif r == 2:
                arcs.append((j, i))
        assert g3c1_nu(4, arcs, "t_scaled", seed=code + 1, mod=P1) == 0

    # ALL 1024 labeled 5v tournaments on G3-C1 with (I+B, I+tB)
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    for mask in range(1024):
        arcs = [(i, j) if (mask >> k) & 1 else (j, i) for k, (i, j) in enumerate(pairs5)]
        assert g3c1_nu(5, arcs, "t_scaled", seed=mask + 1, mod=P1) == 0

    print("  PASS: 14 benchmarks (both primes) + 100 random Eulerian + ALL 729 4v + ALL 1024 5v G3-C1 passed (I+B, I+tB) with 0 failures.")


def check_5_am_gm_and_maxflow_bhall():
    print("[Check 5] Thm 3A-3(a-b) (Exact Fraction AM-GM M-EQC2 on triangle-free & max-flow B^(m)-Hall)...")
    # 5a. Exact Fraction AM-GM fractional matching on 50 random non-Eulerian triangle-free oriented graphs!
    rng = random.Random(505)
    tf_checked = 0
    for trial in range(200):
        n = rng.randint(5, 10)
        arcs = set()
        out_s = [set() for _ in range(n)]
        in_s = [set() for _ in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
        rng.shuffle(pairs)
        for u, v in pairs:
            if (v, u) in arcs:
                continue
            # triangle-free check: adding (u,v) creates a triangle iff (u->w->v) or (u->v->w with u->w) or (w->u->v with w->v)
            if (out_s[u] & in_s[v]) or (out_s[u] & out_s[v]) or (in_s[u] & in_s[v]):
                continue
            if rng.random() < 0.7:
                arcs.add((u, v))
                out_s[u].add(v)
                in_s[v].add(u)
        dp = [len(out_s[i]) for i in range(n)]
        dm = [len(in_s[i]) for i in range(n)]
        mv = [min(dp[i], dm[i]) for i in range(n)]
        if sum(mv) == 0:
            continue
        # Verify exact Fraction AM-GM flow (M1)-(M3)
        h2 = set(arcs)
        for u, v in arcs:
            for w in out_s[v]:
                h2.add((u, w))
        load = {p: Fraction(0) for p in h2}
        row_sum_P = [Fraction(0)] * n
        col_sum_Q = [Fraction(0)] * n
        for u, v in arcs:
            mu, mvv = mv[u], mv[v]
            denom = mu * mu + mvv * mvv
            if denom == 0:
                continue
            alpha = Fraction(mu * mu, denom)
            beta = Fraction(mvv * mvv, denom)
            # P-flow on (u, v)
            f_tot = Fraction(mu, dp[u])
            f_self = alpha * f_tot
            load[(u, v)] += f_self
            row_sum_P[u] += f_self
            if dp[v] > 0:
                f_step = (1 - alpha) * f_tot / dp[v]
                for w in out_s[v]:
                    load[(u, w)] += f_step
                    row_sum_P[u] += f_step
            # Q-flow on (u, v)
            g_tot = Fraction(mvv, dm[v])
            g_self = beta * g_tot
            load[(u, v)] += g_self
            col_sum_Q[v] += g_self
            if dm[u] > 0:
                g_step = (1 - beta) * g_tot / dm[u]
                for x in in_s[u]:
                    load[(x, v)] += g_step
                    col_sum_Q[v] += g_step
        for u in range(n):
            assert row_sum_P[u] == mv[u], (row_sum_P[u], mv[u])
            assert col_sum_Q[u] == mv[u], (col_sum_Q[u], mv[u])
        for p, val in load.items():
            assert val <= 1, f"load {p} = {val} > 1"
        assert 2 * sum(mv) <= len(h2)
        tf_checked += 1
        if tf_checked == 50:
            break
    assert tf_checked == 50

    # 5b. Exact Fraction AM-GM matching A -> A^2 on 30 arbitrary Eulerian digraphs (with triangles & digons)
    eul_checked = 0
    for trial in range(60):
        n, arcs = random_eulerian_digraph(rng, rng.randint(4, 9), allow_digons=True, triangle_free=False)
        if n == 0:
            continue
        out_s = [set() for _ in range(n)]
        in_s = [set() for _ in range(n)]
        for u, v in arcs:
            out_s[u].add(v)
            in_s[v].add(u)
        deg = [len(out_s[i]) for i in range(n)]
        a2 = {(u, w) for u, v in arcs for w in out_s[v]}
        load = {p: Fraction(0) for p in a2}
        for u, v in arcs:
            du, dv = deg[u], deg[v]
            denom = du * du + dv * dv
            sent = Fraction(0)
            for w in out_s[v]:
                val = Fraction(dv, denom)
                load[(u, w)] += val
                sent += val
            for x in in_s[u]:
                val = Fraction(du, denom)
                load[(x, v)] += val
                sent += val
            assert sent == 1
        for val in load.values():
            assert val <= 1
        assert len(a2) >= len(arcs)
        eul_checked += 1
        if eul_checked == 30:
            break
    assert eul_checked == 30

    # 5c. Exact max-flow B^(m)-Hall on ALL 729 4v + ALL 1024 5v tournaments + benchmarks
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for code in range(3**6):
        x = code
        arcs = []
        for i, j in pairs4:
            r = x % 3
            x //= 3
            if r == 1:
                arcs.append((i, j))
            elif r == 2:
                arcs.append((j, i))
        fl, tg = matroid_union_meqc2(4, arcs)
        assert fl == tg
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    for mask in range(1024):
        arcs = [(i, j) if (mask >> k) & 1 else (j, i) for k, (i, j) in enumerate(pairs5)]
        fl, tg = matroid_union_meqc2(5, arcs)
        assert fl == tg
    for n, arcs in [build_obs1_8(), build_obs1_12(), build_W3_2(), build_d21(2, 9), build_gk6(5)]:
        fl, tg = matroid_union_meqc2(n, arcs)
        assert fl == tg == 2 * len(set(arcs))
    print("  PASS: 50 triangle-free non-Eulerian AM-GM Fraction flows + 30 Eulerian |A^2|>=|A| + 1,758 max-flow B^(m)-Hall checks passed.")


def check_6_rectangle_bhall():
    print("[Check 6] Thm 3A-3(c) (Universal Rectangle B-Hall e(S, T_int) + e(S_int, T) <= |S||T| - |S cap T|)...")
    # 6a. Algebraic proof inequality over all tuples 1 <= a <= b <= 15
    for a in range(1, 16):
        for b in range(a, 16):
            for c in range(0, a + 1):
                rhs = a * b - c
                for bc in range(0, c + 1):
                    for by in range(0, b - c + 1):
                        b0 = bc + by
                        lhs = a * (a - 1) // 2 + min((a - bc) * b0, b0 * (b - b0)) + bc * (bc - 1) // 2 + bc * by
                        assert lhs <= rhs
    # 6b. Exhaustive all-(S, T) check across 50 random Eulerian QFree(2) digraphs
    rng = random.Random(606)
    checked = 0
    for _ in range(100):
        n, arcs = random_eulerian_digraph(rng, rng.randint(4, 7), allow_digons=False, triangle_free=False)
        if n == 0 or n > 7:
            continue
        out_s = [set() for _ in range(n)]
        in_s = [set() for _ in range(n)]
        for u, v in arcs:
            out_s[u].add(v)
            in_s[v].add(u)
        for ms in range(1, 1 << n):
            S = {i for i in range(n) if (ms >> i) & 1}
            Sint = {i for i in S if in_s[i].issubset(S)}
            for mt in range(1, 1 << n):
                T = {i for i in range(n) if (mt >> i) & 1}
                Tint = {i for i in T if out_s[i].issubset(T)}
                lhs = sum(len(out_s[u] & Tint) for u in S) + sum(len(out_s[u] & T) for u in Sint)
                rhs = len(S) * len(T) - len(S & T)
                assert lhs <= rhs
        checked += 1
        if checked == 50:
            break
    assert checked == 50
    print("  PASS: Algebraic 3-line bound (a<=b<=15) & exhaustive all-(S,T) rectangle B-Hall across 50 Eulerian QFree(2) graphs verified.")


def check_7_prop_3a_o2_tensor_cancellation():
    print("[Check 7] Prop 3A-O2 (5v 8-arc QFree(2) bivariate tensor cancellation & 4-arc star commutant cancellation)...")
    # G_{5,8} from t=76: arcs = [(1,0),(0,2),(3,0),(0,4),(3,1),(2,3),(4,2),(4,3)]
    arcs58 = [(1, 0), (0, 2), (3, 0), (0, 4), (3, 1), (2, 3), (4, 2), (4, 3)]
    assert is_qfree2(arcs58)
    # Matroid union rank (untruncated M_P v M_Q) == 16 = 2m
    out_n = {i: [] for i in range(5)}
    in_n = {i: [] for i in range(5)}
    for u, v in arcs58:
        out_n[u].append(v)
        in_n[v].append(u)
    h2 = sorted(set(arcs58) | {(u, w) for u, v in arcs58 for w in out_n[v]})
    h2_idx = {p: i for i, p in enumerate(h2)}
    m = len(arcs58)
    adj = [[] for _ in range(2 * m)]
    for idx, (u, v) in enumerate(arcs58):
        adj[idx] = list({h2_idx[(u, v)]} | {h2_idx[(u, w)] for w in out_n[v]})
        adj[m + idx] = list({h2_idx[(u, v)]} | {h2_idx[(x, v)] for x in in_n[u]})
    assert max_bipartite_matching(2 * m, len(h2), adj) == 16 == 2 * m
    # Yet generic Sylvester rank == 15 (nu == 1) on both primes via DD arc 4 -> 2!
    for mod in (P1, P2):
        assert sylvester_nu(5, arcs58, "untied", seed=76, mod=mod) == 1
        # And on G3-C1 (truncated to m_v), kappa == 0!
        assert g3c1_nu(5, arcs58, "untied", seed=76, mod=mod) == 0
        assert g3c1_nu(5, arcs58, "t_scaled", seed=76, mod=mod) == 0
    # 4-arc star {2, 6} -> 5 -> {1, 4} for B_X P - P B_Y: mm = 4, rk = 3 (nu = 1)
    star = [(2, 5), (6, 5), (5, 1), (5, 4)]
    assert commutant_nu(7, star, "untied", seed=1, mod=P1) == 1
    assert commutant_nu(7, star, "t_scaled", seed=1, mod=P1) == 1
    print("  PASS: G_{5,8} (rk_mat=16=2m, rk_syl=15, DD arc 4->2, G3-C1 kappa=0) and 4-arc star verified.")


def check_8_thm_3b_1_g3c1_kappa_and_kh():
    print("[Check 8] Thm 3B-1 (Exact G3-C1 == kappa(B) equivalence & lift-free Generic-Subspace Konig-Hall)...")

    def exact_kappa(n, arcs, seed=42, mod=P1):
        """Compute max_{T, S} (dim K_{T, S} - sum_T t_i^+ - sum_S t_j^-) exactly over all T, S."""
        aset = set(arcs)
        dp = [0] * n
        dm = [0] * n
        out_n = {i: [] for i in range(n)}
        in_n = {i: [] for i in range(n)}
        for u, v in aset:
            dp[u] += 1
            dm[v] += 1
            out_n[u].append(v)
            in_n[v].append(u)
        tp = [max(dp[i] - dm[i], 0) for i in range(n)]
        tm = [max(dm[i] - dp[i], 0) for i in range(n)]
        rng = random.Random(seed)
        X = {e: rng.randrange(1, mod) for e in aset}
        Y = {e: rng.randrange(1, mod) for e in aset}
        for i in range(n):
            X[(i, i)] = 1
            Y[(i, i)] = 1
        best = 0
        for mT in range(1, 1 << n):
            T = [i for i in range(n) if (mT >> i) & 1]
            penT = sum(tp[i] for i in T)
            for mS in range(1, 1 << n):
                S = [j for j in range(n) if (mS >> j) & 1]
                pen = penT + sum(tm[j] for j in S)
                if len(T) * len(S) <= pen + best:
                    continue
                idx_map = {(i, j): k for k, (i, j) in enumerate((i, j) for i in T for j in S)}
                rows = []
                for i in range(n):
                    for j in S:
                        if (i, j) not in aset:
                            r = {}
                            for k in [i] + out_n[i]:
                                if (k, j) in idx_map:
                                    r[idx_map[(k, j)]] = X[(i, k)]
                            if r:
                                rows.append(r)
                for i in T:
                    for j in range(n):
                        if (i, j) not in aset:
                            r = {}
                            for k in [j] + in_n[j]:
                                if (i, k) in idx_map:
                                    r[idx_map[(i, k)]] = Y[(k, j)]
                            if r:
                                rows.append(r)
                dimK = len(idx_map) - rank_mod(rows, mod=mod)
                if dimK - pen > best:
                    best = dimK - pen
        return best

    # Verify exact equality dim ker Phi_V == kappa(B) on 25 random 4v digraphs (WITH digons so kappa > 0 occurs!)
    # plus 15 4v oriented graphs (kappa == 0)
    rng = random.Random(808)
    pos_kappa_seen = 0
    for trial in range(25):
        arcs = [(i, j) for i in range(4) for j in range(4) if i != j and rng.random() < 0.72]
        nu_v = g3c1_nu(4, arcs, "untied", seed=trial + 10, mod=P1)
        kap = exact_kappa(4, arcs, seed=trial + 10, mod=P1)
        assert nu_v == kap, f"Mismatch on digon trial {trial}: nu_v={nu_v}, kap={kap}"
        if kap > 0:
            pos_kappa_seen += 1
    assert pos_kappa_seen >= 5, f"Expected >=5 positive kappa cases, got {pos_kappa_seen}"

    for trial in range(15):
        arcs = []
        for i in range(4):
            for j in range(i + 1, 4):
                r = rng.randrange(3)
                if r == 1:
                    arcs.append((i, j))
                elif r == 2:
                    arcs.append((j, i))
        assert g3c1_nu(4, arcs, "untied", seed=trial + 100, mod=P1) == exact_kappa(4, arcs, seed=trial + 100, mod=P1) == 0

    # Verify Generic-Subspace Konig-Hall bound |(A_j u d^-A_j) cap R_j| >= |d^-A_j| + t_j^- + 1
    # directly on explicit non-Eulerian kernels with kappa > 0 (K_4^<-> + unbalanced tail 4->0, 4->1, 4->2)!
    k4_tail = [(i, j) for i in range(4) for j in range(4) if i != j] + [(4, 0), (4, 1), (4, 2)]
    n = 5
    dp = [0] * n
    dm = [0] * n
    out_n = {i: [] for i in range(n)}
    in_n = {i: [] for i in range(n)}
    for u, v in k4_tail:
        dp[u] += 1
        dm[v] += 1
        out_n[u].append(v)
        in_n[v].append(u)
    tp = [max(dp[i] - dm[i], 0) for i in range(n)]
    tm = [max(dm[i] - dp[i], 0) for i in range(n)]
    # Build Z-system for G3-C1: XZ in A, ZY in A, L_j (XZ)_{I_j, j} = 0, R_i (ZY)_{i, O_i}^T = 0
    rng2 = random.Random(888)
    aset = set(k4_tail)
    X = {e: rng2.randrange(1, P1) for e in aset}
    Y = {e: rng2.randrange(1, P1) for e in aset}
    for i in range(n):
        X[(i, i)] = 1
        Y[(i, i)] = 1
    rows = []
    for i in range(n):
        for j in range(n):
            if (i, j) not in aset:
                rows.append({k * n + j: X[(i, k)] for k in [i] + out_n[i]})
                rows.append({i * n + k: Y[(k, j)] for k in [j] + in_n[j]})
    for j in range(n):
        for _ in range(tm[j]):
            lvec = {u: rng2.randrange(1, P1) for u in in_n[j]}
            row = {}
            for u, lv in lvec.items():
                for k in [u] + out_n[u]:
                    c = k * n + j
                    row[c] = (row.get(c, 0) + lv * X[(u, k)]) % P1
            rows.append(row)
    for i in range(n):
        for _ in range(tp[i]):
            rvec = {v: rng2.randrange(1, P1) for v in out_n[i]}
            row = {}
            for v, rv in rvec.items():
                for k in [v] + in_n[v]:
                    c = i * n + k
                    row[c] = (row.get(c, 0) + rv * Y[(k, v)]) % P1
            rows.append(row)
    basis = nullspace_basis_mod(rows, n * n, mod=P1)
    assert len(basis) == g3c1_nu(n, k4_tail, "untied", seed=888, mod=P1) > 0
    # Check Generic-Subspace Konig-Hall + Near-Disjointness (|O|+|O'| >= 4) on every basis kernel!
    Xmat = [[X.get((i, j), 0) for j in range(n)] for i in range(n)]
    Ymat = [[Y.get((i, j), 0) for j in range(n)] for i in range(n)]
    for vec in basis:
        Z = [[vec[i * n + j] for j in range(n)] for i in range(n)]
        XZ = dense_mul_mod(Xmat, Z, mod=P1)
        ZY = dense_mul_mod(Z, Ymat, mod=P1)
        I_sup = {i for i in range(n) if any(Z[i][j] for j in range(n))}
        J_sup = {j for j in range(n) if any(Z[i][j] for i in range(n))}
        R_sup = {i for i in range(n) if any(XZ[i][j] for j in range(n))}
        S_sup = {j for j in range(n) if any(ZY[i][j] for i in range(n))}
        O_ov = I_sup & S_sup
        Op_ov = J_sup & R_sup
        assert len(O_ov) + len(Op_ov) >= 4
        for j in J_sup:
            Aj = {i for i in range(n) if Z[i][j] != 0}
            Rj = {i for i in range(n) if XZ[i][j] != 0}
            dminus_Aj = {u for u in range(n) if u not in Aj and any(v in Aj for v in out_n[u])}
            assert len((Aj | dminus_Aj) & Rj) >= len(dminus_Aj) + tm[j] + 1
        for i in I_sup:
            Bi = {j for j in range(n) if Z[i][j] != 0}
            Si = {j for j in range(n) if ZY[i][j] != 0}
            dplus_Bi = {w for w in range(n) if w not in Bi and any(v in Bi for v in in_n[w])}
            assert len((Bi | dplus_Bi) & Si) >= len(dplus_Bi) + tp[i] + 1
    print(f"  PASS: G3-C1 == kappa(B) verified on 40 graphs ({pos_kappa_seen} with kappa>0); lift-free Konig-Hall & |O|+|O'|>=4 verified on K4^<->+tail ({len(basis)} basis kernels).")


def check_9_thm_3b_2_non_eulerian_exclusions_and_golden():
    print("[Check 9] Thm 3B-2 (Direct non-Eulerian disjoint-support G3-C1 exclusion & exact Fraction non-Eulerian (GOLDEN))...")
    # 9a. Verify disjoint-support G3-C1 systems on non-Eulerian K_5^<-> + unbalanced tails have kernel == {0} (untied AND tied!)
    arcs_ne5 = [(i, j) for i in range(5) for j in range(5) if i != j] + [(5, 0), (5, 1), (2, 5)]
    n = 6
    dp = [0] * n
    dm = [0] * n
    out_n = {i: [] for i in range(n)}
    in_n = {i: [] for i in range(n)}
    for u, v in arcs_ne5:
        dp[u] += 1
        dm[v] += 1
        out_n[u].append(v)
        in_n[v].append(u)
    tp = [max(dp[i] - dm[i], 0) for i in range(n)]
    tm = [max(dm[i] - dp[i], 0) for i in range(n)]
    aset = set(arcs_ne5)
    rng = random.Random(909)
    disj_tested = 0
    for trial in range(40):
        # Random disjoint (I, S) and (J, R) partitions of V
        I_set = {i for i in range(n) if rng.random() < 0.5}
        J_set = {j for j in range(n) if rng.random() < 0.5}
        if not I_set or not J_set:
            continue
        S_set = set(range(n)) - I_set
        R_set = set(range(n)) - J_set
        for tied in (False, True):
            X = {e: rng.randrange(1, P1) for e in aset}
            Y = dict(X) if tied else {e: rng.randrange(1, P1) for e in aset}
            for i in range(n):
                X[(i, i)] = 1
                Y[(i, i)] = 1
            vars_idx = {(i, j): k for k, (i, j) in enumerate((i, j) for i in sorted(I_set) for j in sorted(J_set))}
            rows = []
            for i in range(n):
                for j in J_set:
                    if (i, j) not in aset or i not in R_set:
                        r = {vars_idx[(k, j)]: X[(i, k)] for k in [i] + out_n[i] if (k, j) in vars_idx}
                        if r:
                            rows.append(r)
            for i in I_set:
                for j in range(n):
                    if (i, j) not in aset or j not in S_set:
                        r = {vars_idx[(i, k)]: Y[(k, j)] for k in [j] + in_n[j] if (i, k) in vars_idx}
                        if r:
                            rows.append(r)
            for j in J_set:
                for _ in range(tm[j]):
                    lvec = {u: rng.randrange(1, P1) for u in in_n[j]}
                    r = {}
                    for u, lv in lvec.items():
                        for k in [u] + out_n[u]:
                            if (k, j) in vars_idx:
                                c = vars_idx[(k, j)]
                                r[c] = (r.get(c, 0) + lv * X[(u, k)]) % P1
                    if r:
                        rows.append(r)
            for i in I_set:
                for _ in range(tp[i]):
                    rvec = {v: rng.randrange(1, P1) for v in out_n[i]}
                    r = {}
                    for v, rv in rvec.items():
                        for k in [v] + in_n[v]:
                            if (i, k) in vars_idx:
                                c = vars_idx[(i, k)]
                                r[c] = (r.get(c, 0) + rv * Y[(k, v)]) % P1
                    if r:
                        rows.append(r)
            assert rank_mod(rows, mod=P1) == len(vars_idx), "Disjoint-support G3-C1 kernel found!"
            disj_tested += 1

    # 9b. Verify exact Fraction Non-Eulerian (GOLDEN) Master Potential Identity with imbalance surplus!
    golden_checked = 0
    for trial in range(20):
        r_dim = rng.choice([2, 3, 4])
        n_v = rng.randint(6, 10)
        # Choose random nonempty I, S subsets, random vectors U_i in Q^r, D_j in (Q^r)^*
        I_verts = sorted(rng.sample(range(n_v), rng.randint(r_dim, n_v - 1)))
        S_verts = sorted(rng.sample(range(n_v), rng.randint(r_dim, n_v - 1)))
        U_vec = {}
        # Ensure span(U_I) = Q^r by assigning standard basis to first r_dim vertices
        for idx, u in enumerate(I_verts):
            if idx < r_dim:
                U_vec[u] = tuple(1 if k == idx else 0 for k in range(r_dim))
            else:
                v = tuple(rng.randint(-2, 2) for _ in range(r_dim))
                if all(c == 0 for c in v):
                    v = (1,) + (0,) * (r_dim - 1)
                U_vec[u] = v
        D_vec = {}
        for j in S_verts:
            if j in U_vec:
                # Choose D_j orthogonal to U_j (zero diagonal!)
                u0 = U_vec[j]
                # pick nonzero orthogonal vector
                nz = next(k for k in range(r_dim) if u0[k] != 0)
                d = [rng.randint(-2, 2) for _ in range(r_dim)]
                # adjust d[nz] so dot(u0, d) == 0
                rem = sum(u0[k] * d[k] for k in range(r_dim) if k != nz)
                # scale all others by u0[nz]
                d = [d[k] * u0[nz] if k != nz else -rem for k in range(r_dim)]
                if all(c == 0 for c in d):
                    other = (nz + 1) % r_dim
                    d = [0] * r_dim
                    d[other] = u0[nz]
                    d[nz] = -u0[other]
                D_vec[j] = tuple(d)
            else:
                d = tuple(rng.randint(-2, 2) for _ in range(r_dim))
                if all(c == 0 for c in d):
                    d = (1,) + (0,) * (r_dim - 1)
                D_vec[j] = d
        # Build a non-Eulerian digraph containing ALL forced arcs (u->j for u in I, j in S, U_u . D_j != 0)
        arcs_g = set()
        forced = set()
        for u in I_verts:
            for j in S_verts:
                if sum(U_vec[u][k] * D_vec[j][k] for k in range(r_dim)) != 0:
                    assert u != j
                    arcs_g.add((u, j))
                    forced.add((u, j))
        # Add random non-forced arcs
        for u in range(n_v):
            for v in range(n_v):
                if u != v and rng.random() < 0.25:
                    arcs_g.add((u, v))
        out_g = {u: {v for a, v in arcs_g if a == u} for u in range(n_v)}
        in_g = {v: {u for u, b in arcs_g if b == v} for v in range(n_v)}
        tp_g = [max(len(out_g[u]) - len(in_g[u]), 0) for u in range(n_v)]
        tm_g = [max(len(in_g[u]) - len(out_g[u]), 0) for u in range(n_v)]
        # Compute r_u = dim span(U_{({u} u O_u) cap I})
        def vec_rank(vecs):
            if not vecs:
                return 0
            rows_r = [{k: Fraction(v[k]) for k in range(r_dim) if v[k] != 0} for v in vecs]
            piv = {}
            for r in rows_r:
                row = dict(r)
                while row:
                    c = min(row)
                    val = row[c]
                    if c in piv:
                        pr = piv[c]
                        for pc, pv in pr.items():
                            nv = row.get(pc, Fraction(0)) - val * pv
                            if nv:
                                row[pc] = nv
                            elif pc in row:
                                del row[pc]
                    else:
                        piv[c] = {k: v / val for k, v in row.items()}
                        break
            return len(piv)

        r_u = {}
        for u in range(n_v):
            nbrs = [w for w in ({u} | out_g[u]) if w in U_vec]
            r_u[u] = vec_rank([U_vec[w] for w in nbrs])
        L_X = sum(r_u.values())
        Delta_tilde = L_X + sum(tp_g[u] for u in I_verts) - len(I_verts) - len(S_verts)
        # Choose a valid flat-feasible potential phi on I_verts: put phi(u) = 1 on the r_dim basis vertices, 0 elsewhere!
        # (Wait: even better, put a random positive weight on the basis vertices <= 1, e.g., Fraction(1) on basis!)
        phi = {u: Fraction(0) for u in range(n_v)}
        for idx in range(r_dim):
            phi[I_verts[idx]] = Fraction(rng.randint(1, 4), 4)
        M_phi = sum(phi[u] for u in I_verts)
        O_set = set(I_verts) & set(S_verts)
        lhs = Delta_tilde - sum(
            M_phi - 1 - sum(phi[w] for w in I_verts if sum(U_vec[w][k] * D_vec[j][k] for k in range(r_dim)) == 0)
            for j in S_verts
        )
        surplus = sum(tp_g[u] * (1 - phi[u]) + tm_g[u] * phi[u] for u in I_verts)
        assert surplus >= 0
        rhs = surplus + sum(
            (r_u[u] - 1)
            - sum(max(phi[w] - phi[u], Fraction(0)) for w in out_g[u] if w in U_vec and (u, w) not in forced)
            - sum(phi[j] for j in O_set if (u, j) in forced)
            for u in I_verts
        )
        assert lhs >= rhs, f"Non-Eulerian (GOLDEN) failed: lhs={lhs} < rhs={rhs}"
        golden_checked += 1
    assert golden_checked == 20
    print(f"  PASS: {disj_tested} non-Eulerian disjoint-support G3-C1 checks (0 kernels) & {golden_checked} exact Fraction non-Eulerian (GOLDEN) checks verified.")


def check_10_t_indep_kernel_vanishing():
    print("[Check 10] Verifying {Z in F^A : supp(BZ) subset A and supp(ZB) subset A} == {0} on Eulerian QFree(2)...")

    def nu_z_bz_zb(n, arcs, seed=42, mod=P1):
        aset = set(arcs)
        alist = sorted(aset)
        m = len(alist)
        aidx = {e: i for i, e in enumerate(alist)}
        out_n = {i: [] for i in range(n)}
        in_n = {i: [] for i in range(n)}
        for u, v in alist:
            out_n[u].append(v)
            in_n[v].append(u)
        rng = random.Random(seed)
        B = {e: rng.randrange(1, mod) for e in alist}
        rows = []
        for i in range(n):
            for j in range(n):
                if (i, j) in aset:
                    continue
                r1 = {aidx[(k, j)]: B[(i, k)] for k in out_n[i] if (k, j) in aidx}
                if r1:
                    rows.append(r1)
                r2 = {aidx[(i, k)]: B[(k, j)] for k in in_n[j] if (i, k) in aidx}
                if r2:
                    rows.append(r2)
        return m - rank_mod(rows, mod=mod)

    c5_12 = [(i, (i + 1) % 5) for i in range(5)] + [(i, (i + 2) % 5) for i in range(5)]
    t7 = [(i, (i + s) % 7) for i in range(7) for s in (1, 2, 4)]
    t11 = [(i, (i + s) % 11) for i in range(11) for s in (1, 3, 4, 5, 9)]
    for name, (n, arcs) in [
        ("C5_12", (5, c5_12)),
        ("T7", (7, t7)),
        ("T11", (11, t11)),
        ("Obs1_8v", build_obs1_8()),
        ("Obs1_12v", build_obs1_12()),
        ("D21_2_9", build_d21(2, 9)),
        ("Lift_TT3", build_balancing_lift(3, [(0, 1), (1, 2), (0, 2)], q=2)),
    ]:
        assert nu_z_bz_zb(n, arcs, seed=7, mod=P1) == 0, f"{name} failed"
        assert nu_z_bz_zb(n, arcs, seed=7, mod=P2) == 0, f"{name} failed mod P2"

    rng = random.Random(1010)
    cnt = 0
    for trial in range(150):
        n, arcs = random_eulerian_digraph(rng, rng.randint(5, 10), allow_digons=False, triangle_free=False)
        if n == 0:
            continue
        assert nu_z_bz_zb(n, arcs, seed=trial + 1, mod=P1) == 0
        cnt += 1
        if cnt == 100:
            break
    assert cnt == 100
    print("  PASS: 7 hard Eulerian benchmarks (both primes) + 100 random Eulerian QFree(2) verified with 0 kernels.")


def main():
    print("=== Cycle 2 Slot 3 Verifier (All-Rank Untied Sylvester & Generic-Subspace M-EQC2) ===")
    check_1_prop_d1_and_ufd_polynomiality()
    check_2_prop_3a_o1_zero_diag_y()
    check_3_thm_3a_2_triangle_free_and_commutant()
    check_4_single_scalar_detuning_sweep()
    check_5_am_gm_and_maxflow_bhall()
    check_6_rectangle_bhall()
    check_7_prop_3a_o2_tensor_cancellation()
    check_8_thm_3b_1_g3c1_kappa_and_kh()
    check_9_thm_3b_2_non_eulerian_exclusions_and_golden()
    check_10_t_indep_kernel_vanishing()
    print("=== ALL 10 CHECKS PASSED (EXIT=0, 0 WARNINGS) ===")


if __name__ == "__main__":
    main()
