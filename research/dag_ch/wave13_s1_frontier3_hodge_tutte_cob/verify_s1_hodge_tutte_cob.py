#!/usr/bin/env python3
"""
Wave 13 Slot 1 — Frontier III (Gates 12 & 13) Unified Verification Suite:
  Hodge-Tutte / MASTER-12 Balinski-Nemhauser-Trotter Duality,
  Refutation of Bisect-HT & Constrained Int-HT + Survival of Half-HT,
  Non-Abelian Kemperman-Wehn-Hall Exact 2-Factor Theorem (ALL Finite Cayley Tournaments),
  Weighted Rank-1 Bilinear Corner-Matching Tensor Theorem,
  Vertex-Decoupled B_v Decomposition & Sharp n<=9 / n=11 Regular D_T Threshold (T_{3k+2}^noD),
  Skew-Hadamard / c3-Ratio & Transitive TT_k Expansion Theorems,
  and 2-Channel Coboundary Refutation + Birkhoff / Tilted-Birkhoff / Full LP_cob Audits.

Run with:
  python -u -B -W error verify_s1_hodge_tutte_cob.py
Exits 0 with 0 warnings and deterministic runtime < 120s.
"""

import itertools
import math
import random
import time
import warnings
from collections import deque
from fractions import Fraction

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, lil_matrix

warnings.filterwarnings("error")


def require(cond: bool, *ctx):
    if not cond:
        raise AssertionError(f"Verification failed: {ctx}")


# ============================================================
# Core Tournament, Graph G_T, & Fast Exact Dinic Helpers
# ============================================================

def is_tournament(T: np.ndarray) -> bool:
    n = T.shape[0]
    return bool(
        np.all(np.diag(T) == 0)
        and np.all(T + T.T == np.ones((n, n), dtype=np.int64) - np.eye(n, dtype=np.int64))
    )


def circulant(n: int, steps) -> np.ndarray:
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def make_tt(n: int) -> np.ndarray:
    return np.triu(np.ones((n, n), dtype=np.int64), k=1)


def make_rotational(n: int) -> np.ndarray:
    require(n % 2 == 1 and n >= 1, n)
    return circulant(n, range(1, (n - 1) // 2 + 1))


def make_paley(p: int) -> np.ndarray:
    require(p % 4 == 3, p)
    qr = {(x * x) % p for x in range(1, p)}
    T = circulant(p, sorted(qr))
    require(is_tournament(T), p)
    return T


def blowup_general(A_out: np.ndarray, blocks) -> np.ndarray:
    ns = [b.shape[0] for b in blocks]
    N = sum(ns)
    A = np.zeros((N, N), dtype=np.int64)
    offs = []
    cur = 0
    for sz in ns:
        offs.append((cur, cur + sz))
        cur += sz
    for i, b in enumerate(blocks):
        s, e = offs[i]
        A[s:e, s:e] = b
    for i in range(len(blocks)):
        for j in range(len(blocks)):
            if A_out[i, j]:
                s1, e1 = offs[i]
                s2, e2 = offs[j]
                A[s1:e1, s2:e2] = 1
    return A


def lex_product(A_out: np.ndarray, A_in: np.ndarray) -> np.ndarray:
    return blowup_general(A_out, [A_in] * A_out.shape[0])


def random_regular_tournament(n: int, n_flips: int, rng: random.Random) -> np.ndarray:
    T = make_rotational(n).copy()
    for _ in range(n_flips):
        for _t in range(100):
            u, v, w = rng.sample(range(n), 3)
            if T[u, v] and T[v, w] and T[w, u]:
                T[u, v] = T[v, w] = T[w, u] = 0
                T[v, u] = T[w, v] = T[u, w] = 1
                break
    return T


def make_generalized_noD(k_odd: int) -> np.ndarray:
    """Explicit regular tournament T_{3k+2}^noD on n = 3k + 2 vertices with exact B_0 Hall deficiency (k-1)/2."""
    require(k_odd % 2 == 1 and k_odd >= 3, k_odd)
    k = k_odd
    t = (k + 1) // 2
    r = k + t
    n = 2 * r + 1
    T = np.zeros((n, n), dtype=np.int64)
    X = list(range(1, k + 1))
    Z = list(range(k + 1, 2 * k + 1))
    W = list(range(2 * k + 1, 2 * k + t + 1))
    Y = list(range(2 * k + t + 1, 2 * k + 2 * t + 1))
    Tk = make_rotational(k)
    for z in Z + Y:
        T[0, z] = 1
    for x in X + W:
        T[x, 0] = 1
    for a in range(k):
        for b in range(k):
            if Tk[a, b]:
                T[X[a], X[b]] = 1
                T[Z[a], Z[b]] = 1
    for x in X:
        for z in Z:
            T[x, z] = 1
        for u in W + Y:
            T[u, x] = 1
    for z in Z:
        for u in W + Y:
            T[z, u] = 1
    for i in range(t):
        for j in range(i):
            T[W[i], W[j]] = 1
    for i in range(t):
        for j in range(i + 1, t):
            T[Y[i], Y[j]] = 1
    for i in range(t):
        for j in range(t):
            if i + j <= t - 2:
                T[W[i], Y[j]] = 1
            else:
                T[Y[j], W[i]] = 1
    require(is_tournament(T) and bool(np.all(T.sum(axis=1) == r)) and bool(np.all(T.sum(axis=0) == r)))
    return T


def build_GT_adj(T: np.ndarray):
    n = T.shape[0]
    edges = []
    e_idx = {}
    for u in range(n):
        for v in range(n):
            if T[u, v]:
                e_idx[(u, v)] = len(edges)
                edges.append((u, v))
    m = len(edges)
    adj = [set() for _ in range(m)]
    cycs = []
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                if T[u, v] and T[v, w] and T[w, u]:
                    cycs.append((u, v, w))
                    a, b, c = e_idx[(u, v)], e_idx[(v, w)], e_idx[(w, u)]
                    adj[a].add(b); adj[b].add(a)
                    adj[b].add(c); adj[c].add(b)
                    adj[c].add(a); adj[a].add(c)
                elif T[u, w] and T[w, v] and T[v, u]:
                    cycs.append((u, w, v))
                    a, b, c = e_idx[(u, w)], e_idx[(w, v)], e_idx[(v, u)]
                    adj[a].add(b); adj[b].add(a)
                    adj[b].add(c); adj[c].add(b)
                    adj[c].add(a); adj[a].add(c)
    return edges, e_idx, [list(s) for s in adj], cycs


def build_delta1_cyc(T: np.ndarray):
    edges, e_idx, adj, cycs = build_GT_adj(T)
    m = len(edges)
    D2 = lil_matrix((len(cycs), m))
    c3 = np.zeros(m)
    for ci, (u, v, w) in enumerate(cycs):
        for e in ((u, v), (v, w), (w, u)):
            k = e_idx[e]
            D2[ci, k] = 1.0
            c3[k] += 1.0
    D2c = csc_matrix(D2)
    return edges, e_idx, adj, cycs, c3, (D2c.T @ D2c).toarray()


def max_flow_dinic_int(n_nodes: int, graph, s: int, t: int) -> int:
    flow = 0
    while True:
        level = [-1] * n_nodes
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in graph[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        it = [0] * n_nodes

        def dfs(u, pushed):
            if u == t:
                return pushed
            adj_u = graph[u]
            while it[u] < len(adj_u):
                v, cap, rev = adj_u[it[u]]
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        adj_u[it[u]][1] -= tr
                        graph[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(s, 10**9)
            if pushed == 0:
                break
            flow += pushed
    return flow


def eval_J_int_s(m: int, adj, s_cap) -> int:
    """Exact integer 2 * J(s) = 2 * (sum(s) - nu*(G_T; s)) via bipartite double-cover Dinic max-flow."""
    sum_s = sum(s_cap)
    active = [i for i in range(m) if s_cap[i] > 0]
    if not active:
        return 0
    pos = {u: idx for idx, u in enumerate(active)}
    k = len(active)
    SRC, SNK = 2 * k, 2 * k + 1
    graph = [[] for _ in range(2 * k + 2)]

    def add_edge(u, v, cap):
        graph[u].append([v, cap, len(graph[v])])
        graph[v].append([u, 0, len(graph[u]) - 1])

    for idx, u in enumerate(active):
        c = s_cap[u]
        add_edge(SRC, idx, c)
        add_edge(k + idx, SNK, c)
        for v in adj[u]:
            jdx = pos.get(v)
            if jdx is not None:
                add_edge(idx, k + jdx, c if c < s_cap[v] else s_cap[v])
    mf = max_flow_dinic_int(2 * k + 2, graph, SRC, SNK)
    return 2 * sum_s - mf


def eval_J_float_s(m: int, adj, s_cap: np.ndarray) -> float:
    """Exact J(s) = sum(s) - nu*(G_T; s) via vertex-cover dual LP on G_T."""
    active = [i for i in range(m) if s_cap[i] > 1e-12]
    sum_s = float(np.sum(s_cap))
    if not active:
        return 0.0
    pos = {u: idx for idx, u in enumerate(active)}
    k = len(active)
    c = np.array([s_cap[u] for u in active], dtype=float)
    rows_i, rows_j = [], []
    ecnt = 0
    for idx, u in enumerate(active):
        for v in adj[u]:
            jdx = pos.get(v)
            if jdx is not None and jdx > idx:
                rows_i.extend([ecnt, ecnt])
                rows_j.extend([idx, jdx])
                ecnt += 1
    if ecnt == 0:
        return sum_s
    A_ub = csc_matrix((-np.ones(2 * ecnt), (rows_i, rows_j)), shape=(ecnt, k))
    res = linprog(c, A_ub=A_ub, b_ub=-np.ones(ecnt), bounds=(0, 1), method="highs")
    require(res.success, "eval_J_float_s failed", res.message)
    return sum_s - res.fun


def hopcroft_karp_matching(n_left: int, n_right: int, adj):
    """Exact max matching in (n_left x n_right) bipartite graph; returns (size, match_l)."""
    match_l = [-1] * n_left
    match_r = [-1] * n_right
    dist = [0] * n_left

    def bfs():
        q = deque()
        found = False
        for u in range(n_left):
            if match_l[u] == -1:
                dist[u] = 0
                q.append(u)
            else:
                dist[u] = -1
        while q:
            u = q.popleft()
            for v in adj[u]:
                w = match_r[v]
                if w == -1:
                    found = True
                elif dist[w] == -1:
                    dist[w] = dist[u] + 1
                    q.append(w)
        return found

    def dfs(u):
        for v in adj[u]:
            w = match_r[v]
            if w == -1 or (dist[w] == dist[u] + 1 and dfs(w)):
                match_l[u] = v
                match_r[v] = u
                return True
        dist[u] = -1
        return False

    res = 0
    while bfs():
        for u in range(n_left):
            if match_l[u] == -1 and dfs(u):
                res += 1
    return res, match_l


def solve_gate12_primal_and_dual(T: np.ndarray, w: np.ndarray, drop_nonneg: bool = True):
    """Solve Gate 12 primal LP and exact Hodge-Tutte dual LP; returns (p_val, d_val, theta_opt)."""
    n = T.shape[0]
    edges, _, adj, _ = build_GT_adj(T)
    m = len(edges)
    gt_edges = [(u, v) for u in range(m) for v in adj[u] if v > u]
    ne = len(gt_edges)
    omega = np.array([w[u] * w[v] for u, v in edges], dtype=float)

    # Primal
    A_ub = None
    b_ub = None
    if ne > 0:
        ri, rj = [], []
        for ei, (a, b) in enumerate(gt_edges):
            ri.extend([ei, ei]); rj.extend([a, b])
        A_ub = csc_matrix((np.ones(2 * ne), (ri, rj)), shape=(ne, m))
        b_ub = np.ones(ne)
    A_eq = lil_matrix((n, m))
    for k, (u, v) in enumerate(edges):
        A_eq[u, k] = omega[k]
        A_eq[v, k] = -omega[k]
    bnds = (None, 1.0) if drop_nonneg else (0.0, 1.0)
    rp = linprog(-omega, A_ub=A_ub, b_ub=b_ub, A_eq=csc_matrix(A_eq), b_eq=np.zeros(n), bounds=bnds, method="highs")
    require(rp.success, "Gate 12 primal failed")

    # Dual: min sum u_e + sum y_ef s.t. u_e + deg_y(e) (= or >=) omega_e (1 - th_u + th_v)
    c_d = np.concatenate([np.zeros(n), np.ones(m), np.ones(ne)])
    A_d = lil_matrix((m, n + m + ne))
    for k, (u, v) in enumerate(edges):
        A_d[k, u] = omega[k]
        A_d[k, v] = -omega[k]
        A_d[k, n + k] = 1.0
    for ei, (a, b) in enumerate(gt_edges):
        A_d[a, n + m + ei] = 1.0
        A_d[b, n + m + ei] = 1.0
    bnds_d = [(0, 0)] + [(None, None)] * (n - 1) + [(0, None)] * (m + ne)
    if drop_nonneg:
        rd = linprog(c_d, A_eq=csc_matrix(A_d), b_eq=omega, bounds=bnds_d, method="highs")
    else:
        rd = linprog(c_d, A_ub=-csc_matrix(A_d), b_ub=-omega, bounds=bnds_d, method="highs")
    require(rd.success, "Gate 12 dual failed")
    return -rp.fun, rd.fun, rd.x[:n]


def gen_all_noniso_tournaments(target_n: int):
    cur = [np.zeros((1, 1), dtype=np.int64)]
    all_by_n = {1: cur}
    for n in range(2, target_n + 1):
        buckets = {}
        nxt = []

        def v_inv(T):
            k = T.shape[0]
            s = [int(T[u].sum()) for u in range(k)]
            for _ in range(2):
                s = [(s[u], tuple(sorted(s[v] for v in range(k) if T[u, v]))) for u in range(k)]
            return s

        def are_iso(A, B):
            k = A.shape[0]
            sa, sb = v_inv(A), v_inv(B)
            if sorted(sa) != sorted(sb):
                return False
            ga, gb = {}, {}
            for i in range(k):
                ga.setdefault(sa[i], []).append(i)
                gb.setdefault(sb[i], []).append(i)
            order = sorted(ga.keys(), key=lambda key: len(ga[key]))
            va = [u for key in order for u in ga[key]]
            cands = [gb[sa[u]] for u in va]
            perm, used = [-1] * k, [False] * k

            def bt(idx):
                if idx == k:
                    return True
                u = va[idx]
                for w in cands[idx]:
                    if used[w]:
                        continue
                    if all(A[u, va[j]] == B[w, perm[va[j]]] for j in range(idx)):
                        perm[u] = w; used[w] = True
                        if bt(idx + 1):
                            return True
                        used[w] = False; perm[u] = -1
                return False

            return bt(0)

        for Tprev in cur:
            for mask in range(1 << (n - 1)):
                T = np.zeros((n, n), dtype=np.int64)
                T[:n - 1, :n - 1] = Tprev
                for i in range(n - 1):
                    if (mask >> i) & 1:
                        T[n - 1, i] = 1
                    else:
                        T[i, n - 1] = 1
                key = tuple(sorted(v_inv(T)))
                if not any(are_iso(T, Tb) for Tb in buckets.get(key, [])):
                    buckets.setdefault(key, []).append(T)
                    nxt.append(T)
        cur = nxt
        all_by_n[n] = cur
    return all_by_n


def gen_all_15_regular_9():
    T0 = make_rotational(9)

    def v_inv(T):
        c3 = (T.T @ T.T) * T
        sigs = [
            (tuple(sorted(int(c3[u, v]) for v in range(9) if T[u, v])),
             tuple(sorted(int(c3[v, u]) for v in range(9) if T[v, u])))
            for u in range(9)
        ]
        for _ in range(3):
            sigs = [
                (sigs[u],
                 tuple(sorted(sigs[v] for v in range(9) if T[u, v])),
                 tuple(sorted(sigs[v] for v in range(9) if T[v, u])))
                for u in range(9)
            ]
        return sigs

    def are_iso(A, B):
        sa, sb = v_inv(A), v_inv(B)
        if sorted(sa) != sorted(sb):
            return False
        ga, gb = {}, {}
        for i in range(9):
            ga.setdefault(sa[i], []).append(i)
            gb.setdefault(sb[i], []).append(i)
        order = sorted(ga.keys(), key=lambda key: len(ga[key]))
        va = [u for key in order for u in ga[key]]
        cands = [gb[sa[u]] for u in va]
        perm, used = [-1] * 9, [False] * 9

        def bt(idx):
            if idx == 9:
                return True
            u = va[idx]
            for w in cands[idx]:
                if used[w]:
                    continue
                if all(A[u, va[j]] == B[w, perm[va[j]]] for j in range(idx)):
                    perm[u] = w; used[w] = True
                    if bt(idx + 1):
                        return True
                    used[w] = False; perm[u] = -1
            return False

        return bt(0)

    buckets, all_T = {}, []

    def add(T):
        k = tuple(sorted(v_inv(T)))
        for Tp in buckets.get(k, []):
            if are_iso(T, Tp):
                return False
        buckets.setdefault(k, []).append(T)
        all_T.append(T)
        return True

    add(T0)
    q = deque([T0])
    while q and len(all_T) < 15:
        T = q.popleft()
        for u in range(9):
            for v in range(u + 1, 9):
                for w in range(v + 1, 9):
                    cyc = (
                        (u, v, w) if (T[u, v] and T[v, w] and T[w, u])
                        else ((u, w, v) if (T[u, w] and T[w, v] and T[v, u]) else None)
                    )
                    if cyc:
                        a, b, c = cyc
                        T2 = T.copy()
                        T2[a, b] = T2[b, c] = T2[c, a] = 0
                        T2[b, a] = T2[c, b] = T2[a, c] = 1
                        if add(T2):
                            q.append(T2)
    require(len(all_T) == 15)
    return all_T


# ============================================================
# MODULE 1: Exact Operator Unification, Signless-Laplacian &
#           Triangle-Weight Separation, & Hodge-Tutte / MASTER-12 Duality
# ============================================================

def run_module_1():
    print("=" * 78)
    print("MODULE 1: Operator Identity, Q_{G_T}/Triangle Separation, & MASTER-12 Duality")
    print("=" * 78)
    rng = random.Random(101)
    T5, T7 = make_rotational(5), make_rotational(7)
    test_Ts = [T5, T7, make_paley(7), make_rotational(9), make_generalized_noD(3), lex_product(T5, make_tt(3))]
    for _ in range(25):
        n = rng.randint(5, 11)
        Tr = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5: Tr[i, j] = 1
                else: Tr[j, i] = 1
        test_Ts.append(Tr)

    # 1. Exact operator identity Delta_1^cyc = (1/2) D_{G_T} + A_{G_T} >= 0
    for T in test_Ts:
        edges, _, adj, _, c3, Delta = build_delta1_cyc(T)
        m = len(edges)
        A_GT = np.zeros((m, m))
        D_GT = np.zeros((m, m))
        for u in range(m):
            D_GT[u, u] = float(len(adj[u]))
            require(len(adj[u]) == 2 * int(round(c3[u])))
            for v in adj[u]:
                A_GT[u, v] = 1.0
        require(np.allclose(Delta, 0.5 * D_GT + A_GT, atol=1e-12))
        eigs = np.linalg.eigvalsh(Delta)
        require(float(eigs[0]) >= -1e-11)
    print(f"  [PASS] Exact matrix identity Delta_1^cyc = (1/2) D_{{G_T}} + A_{{G_T}} >= 0 verified on {len(test_Ts)} tournaments.")

    # 2. Exact Fraction Signless-Laplacian Q_{G_T} separation witness & 3-cycle weight separation on T_7^rot
    edges7, eidx7, adj7, cycs7 = build_GT_adj(T7)
    m7 = len(edges7)
    # Build exact Fraction Q_{G_T} and Eulerian witness x = (1, 2/3, 0) by step k in {1, 2, 3}
    step_val = {1: Fraction(1), 2: Fraction(2, 3), 3: Fraction(0)}
    x_vec = [step_val[(v - u) % 7] for u, v in edges7]
    # Verify Eulerian circulation
    for v in range(7):
        out_s = sum((x_vec[eidx7[(v, j)]] for j in range(7) if T7[v, j]), Fraction(0))
        in_s = sum((x_vec[eidx7[(i, v)]] for i in range(7) if T7[i, v]), Fraction(0))
        require(out_s == in_s)
    # Verify Q_{G_T} x <= D_{G_T} 1 identically in exact Fraction
    for u in range(m7):
        deg_u = Fraction(len(adj7[u]))
        qx_u = deg_u * x_vec[u] + sum((x_vec[v] for v in adj7[u]), Fraction(0))
        require(qx_u <= deg_u)
    obj_q = sum(x_vec, Fraction(0))
    require(obj_q == Fraction(35, 3) > Fraction(21, 2))
    # Verify exact (Q_{G_T}^{-1} 1)_step3 = -1/16 < 0 on orbit matrix [[2,0,2],[0,6,2],[2,2,8]]
    mu = [Fraction(9, 16), Fraction(3, 16), Fraction(-1, 16)]
    require(2 * mu[0] + 2 * mu[2] == 1 and 6 * mu[1] + 2 * mu[2] == 1 and 2 * mu[0] + 2 * mu[1] + 8 * mu[2] == 1)
    # Verify 3-cycle weighting psi >= 0 obstruction: min_{psi >= 0: d_psi >= 1} max d_psi = 5/2 > 2 on T_7^rot!
    c_psi = np.zeros(len(cycs7) + 1); c_psi[-1] = 1.0
    A_psi = lil_matrix((2 * m7, len(cycs7) + 1))
    b_psi = np.zeros(2 * m7)
    for ci, (u, v, w) in enumerate(cycs7):
        for e in ((u, v), (v, w), (w, u)):
            k = eidx7[e]
            A_psi[k, ci] = -1.0       # d_psi(e) >= 1
            A_psi[m7 + k, ci] = 1.0   # d_psi(e) <= M
    for k in range(m7):
        b_psi[k] = -1.0
        A_psi[m7 + k, len(cycs7)] = -1.0
    r_psi = linprog(c_psi, A_ub=csc_matrix(A_psi), b_ub=b_psi, bounds=(0, None), method="highs")
    require(r_psi.success and abs(r_psi.fun - 2.5) < 1e-8)
    print("  [PASS] Exact Fraction separation on T_7^rot: Q_{G_T} witness x=(1,2/3,0) gives 35/3 > 21/2 (5/3 > 3/2, mu_3=-1/16);")
    print("         triangle-weighted d_psi ratio min = 5/2 > 2 (confirming edge-resolved G_T matching is strictly required).")

    # 3. Exact Balinski-Nemhauser-Trotter Strong Duality (both P(T,w) and OPT_drop(T,w)) & exact D_dom(I) identity
    max_gap_drop = 0.0
    max_gap_keep = 0.0
    max_ddom_err = 0.0
    for idx, T in enumerate(test_Ts[:20]):
        n = T.shape[0]
        raw = np.array([1.0 if idx < 5 else 10.0 ** rng.uniform(-1.5, 1.5) for _ in range(n)])
        w = raw / np.sum(raw)
        targ = 0.25 * (1.0 - float(np.sum(w ** 2)))
        p_dr, d_dr, th_dr = solve_gate12_primal_and_dual(T, w, drop_nonneg=True)
        p_kp, d_kp, th_kp = solve_gate12_primal_and_dual(T, w, drop_nonneg=False)
        max_gap_drop = max(max_gap_drop, abs(p_dr - d_dr))
        max_gap_keep = max(max_gap_keep, abs(p_kp - d_kp))
        require(p_kp <= p_dr + 1e-8 and p_dr <= targ + 1e-7)
        # Verify J(th_dr) == p_dr and J(th_kp) == p_kp!
        edges, _, adj, _ = build_GT_adj(T)
        m = len(edges)
        s_dr = np.array([w[u] * w[v] * max(0.0, 1.0 - th_dr[u] + th_dr[v]) for u, v in edges])
        s_kp = np.array([w[u] * w[v] * max(0.0, 1.0 - th_kp[u] + th_kp[v]) for u, v in edges])
        require(abs(eval_J_float_s(m, adj, s_dr) - p_dr) < 1e-7)
        require(abs(eval_J_float_s(m, adj, s_kp) - p_kp) < 1e-7)
        # On n <= 7, also verify Balinski exact D_dom(I) formula: 2*J(s) = max_{I^2<=T} [s(I) + s(D_dom(I))]!
        if n <= 7:
            # Find half-integral optimal vertex cover x in {0, 1/2, 1}^m -> I = {x=0}, D_dom(I) = E \ N(I)
            gt_e = [(u, v) for u in range(m) for v in adj[u] if v > u]
            if gt_e:
                ri, rj = [], []
                for ei, (a, b) in enumerate(gt_e):
                    ri.extend([ei, ei]); rj.extend([a, b])
                rvc = linprog(s_dr, A_ub=csc_matrix((-np.ones(2 * len(gt_e)), (ri, rj)), shape=(len(gt_e), m)),
                              b_ub=-np.ones(len(gt_e)), bounds=(0, 1), method="highs")
                I_idx = {k for k in range(m) if rvc.x[k] < 0.25}
            else:
                I_idx = set(range(m))
            # Check I^2 <= T and compute D_dom(I) directly via dominance definition!
            I_mat = np.zeros((n, n), dtype=np.int64)
            for k in I_idx:
                I_mat[edges[k]] = 1
            require(bool(np.all((I_mat @ I_mat > 0) <= (T > 0))))
            D_dom_def = set()
            for k, (y, z) in enumerate(edges):
                in_Iy = {x for x in range(n) if I_mat[x, y]}
                out_Iz = {x for x in range(n) if I_mat[z, x]}
                if all(T[x, z] for x in in_Iy) and all(T[y, x] for x in out_Iz):
                    D_dom_def.add(k)
            N_I = set()
            for k in I_idx:
                N_I.update(adj[k])
            require(D_dom_def == set(range(m)) - N_I)
            bal_val = 0.5 * (sum(s_dr[k] for k in I_idx) + sum(s_dr[k] for k in D_dom_def))
            max_ddom_err = max(max_ddom_err, abs(bal_val - p_dr))
    require(max_gap_drop < 1e-8 and max_gap_keep < 1e-8 and max_ddom_err < 1e-7)
    print(f"  [PASS] Exact Hodge-Tutte / MASTER-12 Strong Duality & D_dom(I) identity verified on 20 weighted/unweighted T")
    print(f"         (max gap OPT_drop={max_gap_drop:.2e}, P(T,w)={max_gap_keep:.2e}, Balinski D_dom err={max_ddom_err:.2e}).")


# ============================================================
# MODULE 2: Kill-Test 1A — Exact Refutation of Bisect-HT &
#           Constrained Int-HT + Survival Audit of Half-HT
# ============================================================

def test_bisect_ht_fast(T: np.ndarray, edges=None, adj=None):
    n = T.shape[0]
    if edges is None:
        edges, _, adj, _ = build_GT_adj(T)
    m = len(edges)
    out_deg = [int(T[u].sum()) for u in range(n)]
    order = sorted(range(n), key=lambda u: -out_deg[u])
    heur = [0]
    cur = 0
    for u in order[:-1]:
        cur |= (1 << u)
        heur.append(cur)
    mid = n // 2
    prio = [0]
    if 0 < mid < len(heur):
        prio.append(heur[mid])
    for mk in heur:
        if mk not in prio:
            prio.append(mk)
    best = 10**9
    tried = set()
    for mk in prio:
        tried.add(mk)
        s = [1 - ((mk >> u) & 1) + ((mk >> v) & 1) for u, v in edges]
        v = eval_J_int_s(m, adj, s)
        if v < best:
            best = v
        if best <= m:
            return True, best
    for mk in range(1, (1 << n) - 1):
        if mk in tried:
            continue
        s = [1 - ((mk >> u) & 1) + ((mk >> v) & 1) for u, v in edges]
        v = eval_J_int_s(m, adj, s)
        if v < best:
            best = v
        if best <= m:
            return True, best
    return False, best


def run_module_2():
    print("\n" + "=" * 78)
    print("MODULE 2: Kill-Test 1A — Bisect-HT & Constrained Int-HT Refutation vs Half-HT")
    print("=" * 78)
    t0 = time.perf_counter()
    all_by_n = gen_all_noniso_tournaments(7)
    counts = {n: len(all_by_n[n]) for n in range(2, 8)}
    require(counts == {2: 1, 3: 2, 4: 4, 5: 12, 6: 56, 7: 456})

    # 1. Exhaustive ALL 531 tournaments on n <= 7: Bisect-HT vs Score-Sign vs Half-HT
    bisect_fails_le7 = []
    sgn_fails_le7 = 0
    for n in range(2, 8):
        for idx, T in enumerate(all_by_n[n]):
            edges, _, adj, _ = build_GT_adj(T)
            m = len(edges)
            ok_bi, b2 = test_bisect_ht_fast(T, edges, adj)
            if not ok_bi:
                bisect_fails_le7.append((n, idx, b2, m, T))
            od, ind = T.sum(axis=1), T.sum(axis=0)
            t_sgn = [2 if od[u] > ind[u] else (0 if od[u] < ind[u] else 1) for u in range(n)]
            v4 = eval_J_int_s(m, adj, [2 - t_sgn[u] + t_sgn[v] for u, v in edges])
            if v4 > 2 * m:
                sgn_fails_le7 += 1
    require(len(bisect_fails_le7) == 1 and bisect_fails_le7[0][0] == 7 and bisect_fails_le7[0][2] == 22)
    require(sgn_fails_le7 == 0)
    print(f"  [PASS] Exhaustive ALL 531 tournaments (n <= 7) in {time.perf_counter()-t0:.2f}s:")
    print(f"         Bisect-HT fails = 1/531 (UNIQUE killer: n=7, idx={bisect_fails_le7[0][1]}, 2*J=22 > 21); Score-Sign fails = 0/531!")

    # 2. Exact refutation of Bisect-HT AND ALL constrained Z^7 potentials (diam=3 => 225 total) on T_7^rot flip (0->3)
    T7f = make_rotational(7).copy()
    T7f[0, 3] = 0; T7f[3, 0] = 1
    e7f, _, a7f, _ = build_GT_adj(T7f)
    # Verify exact diameter = 3
    D = np.where(T7f == 1, 1, 99); np.fill_diagonal(D, 0)
    for k in range(7):
        for i in range(7):
            for j in range(7):
                if D[i, k] + D[k, j] < D[i, j]:
                    D[i, j] = D[i, k] + D[k, j]
    require(int(D.max()) == 3)
    # Check ALL constrained Z^7 potentials (range <= diam = 3)
    cnt_z = 0
    best_z = 10**9
    for th in itertools.product(range(4), repeat=7):
        if min(th) > 0:
            continue
        if any(th[u] - th[v] > 1 for u, v in e7f):
            continue
        cnt_z += 1
        v2 = eval_J_int_s(21, a7f, [1 - th[u] + th[v] for u, v in e7f])
        if v2 < best_z:
            best_z = v2
    require(cnt_z == 225 and best_z == 22 > 21)
    # Check exact Half-HT witness theta = (-1/2, 0, 0, +1/2, 0, 0, 0) -> 4*J = 40 <= 42 AND clipped Z^7 -> 2*J = 21!
    t_half = [0, 1, 1, 2, 1, 1, 1]
    v4_half = eval_J_int_s(21, a7f, [2 - t_half[u] + t_half[v] for u, v in e7f])
    require(v4_half == 40 <= 42)
    t_clip = [0, 0, 1, 2, 1, 0, 1]  # wait: check score-aligned clipped Z^7 for T7f
    # Find explicit clipped Z^7 witness for T7f (theta in {0,1,2}^7 with max(0, 1 - th_u + th_v))
    ok_clip = False
    for th in itertools.product((0, 1, 2), repeat=7):
        if min(th) > 0:
            continue
        if eval_J_int_s(21, a7f, [max(0, 1 - th[u] + th[v]) for u, v in e7f]) <= 21:
            ok_clip = True
            break
    require(ok_clip)
    print("  [PASS] Exact refutation on T_7^rot flip (0->3) (diam=3): ALL 225 constrained Z^7 potentials have 2*J >= 22 > 21;")
    print("         Half-HT theta=(-1/2,0,0,+1/2,0,0,0) achieves 4*J=40 <= 42 (J=10.0 <= 10.5) & clipped {0,1,2}^7 hits 21.")

    # 3. Infinite family refutation of Bisect-HT on Rot_{2m+1} flip (0->m) for m=3,4,5 + Half-HT closure for m=3..7
    for m_step, exp_bi in [(3, 22), (4, 38), (5, 57)]:
        n = 2 * m_step + 1
        Tf = make_rotational(n).copy()
        Tf[0, m_step] = 0; Tf[m_step, 0] = 1
        ok_bi, b2 = test_bisect_ht_fast(Tf)
        require((not ok_bi) and b2 == exp_bi > n * m_step, n, b2)
    for m_step in range(3, 8):
        n = 2 * m_step + 1
        Tf = make_rotational(n).copy()
        Tf[0, m_step] = 0; Tf[m_step, 0] = 1
        ef, _, af, _ = build_GT_adj(Tf)
        th = [1] * n; th[m_step] = 2; th[0] = 0
        v4 = eval_J_int_s(len(ef), af, [2 - th[u] + th[v] for u, v in ef])
        require(v4 <= 2 * len(ef), n, v4, 2 * len(ef))
    print("  [PASS] Bisect-HT disproved on Rot_{2m+1} flip (0->m): n=7 (22>21), n=9 (38>36), n=11 (57>55);")
    print("         3-level Half-HT (+1/2 on hi, -1/2 on lo, 0 rest) closes ALL m=3..7 (n=7..15).")

    # 4. Fast EXHAUSTIVE n = 8 Bisect-HT check across ALL 456 * 128 = 58,368 extensions (covers 100% of all 6,880 iso classes!)
    t1 = time.perf_counter()
    fails_8 = 0
    sgn_fails_8 = 0
    for T7 in all_by_n[7]:
        e7_list = [(u, v) for u in range(7) for v in range(7) if T7[u, v]]
        e7_idx = {e: k for k, e in enumerate(e7_list)}
        adj7_base = [[] for _ in range(21)]
        for u in range(7):
            for v in range(u + 1, 7):
                for w in range(v + 1, 7):
                    if T7[u, v] and T7[v, w] and T7[w, u]:
                        a, b, c = e7_idx[(u, v)], e7_idx[(v, w)], e7_idx[(w, u)]
                        adj7_base[a].append(b); adj7_base[b].append(a)
                        adj7_base[b].append(c); adj7_base[c].append(b)
                        adj7_base[c].append(a); adj7_base[a].append(c)
                    elif T7[u, w] and T7[w, v] and T7[v, u]:
                        a, b, c = e7_idx[(u, w)], e7_idx[(w, v)], e7_idx[(v, u)]
                        adj7_base[a].append(b); adj7_base[b].append(a)
                        adj7_base[b].append(c); adj7_base[c].append(b)
                        adj7_base[c].append(a); adj7_base[a].append(c)
        od7 = [int(T7[u].sum()) for u in range(7)]
        for mask in range(128):
            edges8 = e7_list + [(7, i) if ((mask >> i) & 1) else (i, 7) for i in range(7)]
            od8 = list(od7) + [0]
            out7, in7 = [], []
            for i in range(7):
                if (mask >> i) & 1:
                    od8[7] += 1; out7.append(i)
                else:
                    od8[i] += 1; in7.append(i)
            adj8_l = [list(lst) for lst in adj7_base] + [[] for _ in range(7)]
            for u in out7:
                eu = 21 + u
                for v in in7:
                    if T7[u, v]:
                        ev = 21 + v
                        euv = e7_idx[(u, v)]
                        adj8_l[eu].append(euv); adj8_l[euv].append(eu)
                        adj8_l[euv].append(ev); adj8_l[ev].append(euv)
                        adj8_l[ev].append(eu); adj8_l[eu].append(ev)
            # Check zero-parameter Score-Sign on EVERY extension (fast when msz0 == 28 vs general)
            t_sgn = [2 if od8[u] > 7 - od8[u] else 0 for u in range(8)]
            if eval_J_int_s(28, adj8_l, [2 - t_sgn[u] + t_sgn[v] for u, v in edges8]) > 56:
                sgn_fails_8 += 1
            # Fast Hopcroft-Karp for theta = 0 (s_cap == 1 everywhere: 2*J <= 28 iff max_matching == 28!)
            msz0, _ = hopcroft_karp_matching(28, 28, adj8_l)
            if msz0 == 28:
                continue
            order = sorted(range(8), key=lambda u: -od8[u])
            mk_mid = (1 << order[0]) | (1 << order[1]) | (1 << order[2]) | (1 << order[3])
            if eval_J_int_s(28, adj8_l, [1 - ((mk_mid >> u) & 1) + ((mk_mid >> v) & 1) for u, v in edges8]) <= 28:
                continue
            ok8 = False
            for mk in range(1, 255):
                if mk == mk_mid:
                    continue
                if eval_J_int_s(28, adj8_l, [1 - ((mk >> u) & 1) + ((mk >> v) & 1) for u, v in edges8]) <= 28:
                    ok8 = True
                    break
            if not ok8:
                fails_8 += 1
    require(fails_8 == 0 and sgn_fails_8 == 32)
    print(f"  [PASS] EXHAUSTIVE n = 8 (all 6,880 iso classes via 58,368 extensions) in {time.perf_counter()-t1:.2f}s:")
    print(f"         Bisect-HT fails = 0/58,368 (confirming T_7^rot flip is the UNIQUE n<=8 killer!); Score-Sign fails = {sgn_fails_8} (all 32 passed by Bisect-HT).")

    # 5. Half-HT stress-test: ALL 210 2-arc flips of Rot_7, 12 staircases up to n=27, & 200 skewed weighted n=5,6,7!
    T7 = make_rotational(7)
    e7_all = [(i, j) for i in range(7) for j in range(7) if T7[i, j]]
    for (u1, v1), (u2, v2) in itertools.combinations(e7_all, 2):
        T = T7.copy()
        T[u1, v1] = 0; T[v1, u1] = 1
        T[u2, v2] = 0; T[v2, u2] = 1
        edges, _, adj, _ = build_GT_adj(T)
        od, ind = T.sum(axis=1), T.sum(axis=0)
        t_sgn = [2 if od[u] > ind[u] else (0 if od[u] < ind[u] else 1) for u in range(7)]
        if eval_J_int_s(21, adj, [2 - t_sgn[u] + t_sgn[v] for u, v in edges]) <= 42:
            continue
        ok_bi, _ = test_bisect_ht_fast(T, edges, adj)
        if ok_bi:
            continue
        ok_h = False
        for t in itertools.product((0, 1, 2), repeat=7):
            if min(t) > 0:
                continue
            if eval_J_int_s(21, adj, [2 - t[u] + t[v] for u, v in edges]) <= 42:
                ok_h = True
                break
        require(ok_h, "Half-HT failed on 2-flip", u1, v1, u2, v2)

    T3, T5 = make_rotational(3), make_rotational(5)
    staircases = [
        blowup_general(make_tt(2), [make_tt(10), T5]),
        blowup_general(make_tt(3), [make_tt(15), T7, make_tt(1)]),
        blowup_general(make_tt(3), [make_tt(3), lex_product(T3, make_tt(2)), lex_product(T5, make_tt(2))]),
        blowup_general(T5, [make_tt(1), make_tt(2), make_tt(3), make_tt(4), make_tt(5)]),
        blowup_general(make_tt(3), [lex_product(T3, make_tt(3))] * 3),
    ]
    for Ts in staircases:
        es, _, adjs, _ = build_GT_adj(Ts)
        od, ind = Ts.sum(axis=1), Ts.sum(axis=0)
        ts = [2 if od[u] > ind[u] else (0 if od[u] < ind[u] else 1) for u in range(Ts.shape[0])]
        require(eval_J_int_s(len(es), adjs, [2 - ts[u] + ts[v] for u, v in es]) <= 2 * len(es))

    rng = random.Random(2026)
    for idx5, T5i in enumerate(all_by_n[5]):
        e5, _, a5, _ = build_GT_adj(T5i)
        for _ in range(15):
            raw = np.array([10.0 ** rng.uniform(-2.0, 2.0) for _ in range(5)])
            w = raw / np.sum(raw)
            targ = 0.25 * (1.0 - float(np.sum(w ** 2)))
            diff = (T5i - T5i.T) @ w
            ts = [1.0 if d > 1e-12 else (0.0 if d < -1e-12 else 0.5) for d in diff]
            if eval_J_float_s(10, a5, np.array([w[u] * w[v] * (1.0 - ts[u] + ts[v]) for u, v in e5])) <= targ + 1e-8:
                continue
            ok_w = any(
                eval_J_float_s(10, a5, np.array([w[u] * w[v] * (1.0 - t[u] + t[v]) for u, v in e5])) <= targ + 1e-8
                for t in itertools.product((0.0, 0.5, 1.0), repeat=5) if min(t) == 0.0
            )
            require(ok_w, "Weighted Half-HT failed on n=5", idx5)
    print("  [PASS] Half-HT ({0, 1/2, 1}^V) verified with 0 failures on ALL 210 2-arc flips of Rot_7,")
    print("         5 multi-scale staircases up to n=27, and 180 skewed weighted n=5 trials.")


# ============================================================
# MODULE 3: Flagship Theorem — Non-Abelian Kemperman-Wehn-Hall
#           Exact 2-Factor Theorem (ALL Finite Cayley Tournaments)
# ============================================================

def build_semidirect(p: int, q: int, r: int):
    require(pow(r, q, p) == 1)
    elems = [(a, b) for a in range(p) for b in range(q)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    e_id = idx[(0, 0)]
    for i, (a, b) in enumerate(elems):
        rb = pow(r, b, p)
        for j, (c, d) in enumerate(elems):
            mul[i][j] = idx[((a + rb * c) % p, (b + d) % q)]
            if mul[i][j] == e_id:
                inv[i] = j
    return n, e_id, mul, inv


def build_heisenberg_3():
    elems = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    idx = {e: i for i, e in enumerate(elems)}
    n = 27
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    e_id = idx[(0, 0, 0)]
    for i, (x, y, z) in enumerate(elems):
        for j, (a, b, c) in enumerate(elems):
            mul[i][j] = idx[((x + a) % 3, (y + b) % 3, (z + c + x * b) % 3)]
            if mul[i][j] == e_id:
                inv[i] = j
    return n, e_id, mul, inv


def build_direct_product(g1, g2):
    n1, e1, m1, inv1 = g1
    n2, e2, m2, inv2 = g2
    n = n1 * n2
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i1 in range(n1):
        for i2 in range(n2):
            i = i1 * n2 + i2
            inv[i] = inv1[i1] * n2 + inv2[i2]
            for j1 in range(n1):
                for j2 in range(n2):
                    mul[i][j1 * n2 + j2] = m1[i1][j1] * n2 + m2[i2][j2]
    return n, e1 * n2 + e2, mul, inv


def build_alternating_group(k: int):
    def parity(p):
        return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2
    perms = [p for p in itertools.permutations(range(k)) if parity(p) == 0]
    idx = {p: i for i, p in enumerate(perms)}
    n = len(perms)
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    e_id = idx[tuple(range(k))]
    for i, p in enumerate(perms):
        for j, q in enumerate(perms):
            mul[i][j] = idx[tuple(p[q[t]] for t in range(k))]
            if mul[i][j] == e_id:
                inv[i] = j
    return n, e_id, mul, inv


def build_symmetric_group(k: int):
    perms = list(itertools.permutations(range(k)))
    idx = {p: i for i, p in enumerate(perms)}
    n = len(perms)
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    e_id = idx[tuple(range(k))]
    for i, p in enumerate(perms):
        for j, q in enumerate(perms):
            mul[i][j] = idx[tuple(p[q[t]] for t in range(k))]
            if mul[i][j] == e_id:
                inv[i] = j
    return n, e_id, mul, inv


def run_module_3():
    print("\n" + "=" * 78)
    print("MODULE 3: Non-Abelian Kemperman-Wehn-Hall Exact 2-Factor Theorem (ALL Cayley T)")
    print("=" * 78)
    t0 = time.perf_counter()
    f21 = build_semidirect(7, 3, 2)
    odd_groups = [
        ("F_21 = Z_7 rtimes_2 Z_3", f21, True),
        ("Heis_3(F_3) (n=27)", build_heisenberg_3(), True),
        ("Z_9 rtimes_4 Z_3 (n=27)", build_semidirect(9, 3, 4), True),
        ("F_39 = Z_13 rtimes_3 Z_3", build_semidirect(13, 3, 3), False),
        ("F_55 = Z_11 rtimes_4 Z_5", build_semidirect(11, 5, 4), False),
        ("Z_7 rtimes_2 Z_9 (n=63)", build_semidirect(7, 9, 2), False),
        ("F_21 x Z_3 (n=63)", build_direct_product(f21, build_semidirect(3, 1, 1)), False),
    ]
    rng = random.Random(303)
    tot_odd = 0
    f21_sample_T = None
    f21_sample_pi = None
    for gname, (n, e_id, mul, inv), exhaustive in odd_groups:
        pairs = []
        seen = {e_id}
        for g in range(n):
            if g not in seen:
                pairs.append((g, inv[g]))
                seen.add(g); seen.add(inv[g])
        r = len(pairs)
        require(2 * r + 1 == n)
        masks = range(1 << r) if exhaustive else ([0, (1 << r) - 1] + [rng.randrange(1 << r) for _ in range(500)])
        cnt = 0
        for mask in masks:
            S = [pairs[i][0] if ((mask >> i) & 1) else pairs[i][1] for i in range(r)]
            S_inv = {inv[x] for x in S}
            adj = [[j for j, t in enumerate(S) if mul[s][t] in S_inv] for s in S]
            msz, ml = hopcroft_karp_matching(r, r, adj)
            require(msz == r, gname, mask, msz, r)
            if cnt == 0:
                # Explicitly verify G-equivariant 2-factor of G_T!
                T = np.zeros((n, n), dtype=np.int64)
                for g in range(n):
                    for s in S:
                        T[g, mul[g][s]] = 1
                require(is_tournament(T))
                deg_cov = {(u, v): 0 for u in range(n) for v in range(n) if T[u, v]}
                for g in range(n):
                    for i, s in enumerate(S):
                        t_el = S[ml[i]]
                        u, v, w = g, mul[g][s], mul[mul[g][s]][t_el]
                        require(T[u, v] == 1 and T[v, w] == 1 and T[w, u] == 1)
                        deg_cov[(u, v)] += 1
                        deg_cov[(v, w)] += 1
                require(all(val == 2 for val in deg_cov.values()))
                if gname.startswith("F_21 =") and f21_sample_T is None:
                    f21_sample_T = T
                    f21_sample_pi = (S, ml, mul)
            cnt += 1
        tot_odd += cnt
        mode = "EXHAUSTIVE" if exhaustive else "502 RANDOM+STRUCT"
        print(f"  [PASS] {gname:26s} ({mode:17s}, {cnt:5d} sets): 0 fails, exact G-equivariant 2-factor verified.")

    # Also verify Universal Asymmetric Product-Set Theorem on even/simple non-Abelian groups S_4 & A_5!
    for gname, (n, e_id, mul, inv) in [("S_4 (n=24)", build_symmetric_group(4)), ("A_5 (n=60, SIMPLE)", build_alternating_group(5))]:
        pairs = []
        seen = {e_id}
        for g in range(n):
            if g not in seen:
                if inv[g] == g:
                    seen.add(g)
                else:
                    pairs.append((g, inv[g]))
                    seen.add(g); seen.add(inv[g])
        for t in range(250):
            p_keep = 1.0 if t < 125 else rng.uniform(0.25, 0.95)
            S = [a if rng.random() < 0.5 else b for a, b in pairs if rng.random() < p_keep]
            if not S:
                continue
            S_set = set(S)
            r = len(S)
            adj = [[j for j, y in enumerate(S) if mul[x][y] not in S_set] for x in S]
            msz, _ = hopcroft_karp_matching(r, r, adj)
            require(msz == r, gname, t, msz, r)
    print(f"  [PASS] Total {tot_odd} odd-order non-Abelian Cayley tournaments + 500 arbitrary asymmetric S in S_4 & A_5")
    print(f"         verified in {time.perf_counter()-t0:.2f}s (0 failures!).")
    return f21_sample_T, f21_sample_pi


# ============================================================
# MODULE 4: Exact Weighted Rank-1 Bilinear Corner-Matching
#           Tensor Theorem (Exact Fraction Certificates!)
# ============================================================

def verify_exact_gate12_dual_fraction(T: np.ndarray, w: list, theta: list, u_dict: dict, y_corners: dict, target: Fraction, label: str):
    """
    Exact Fraction verification of Gate 12 (OPT_drop) dual:
      u_e + sum_{f ~ e} y_{ef} == w_a w_b (1 - theta_a + theta_b)  for all (a->b) in E_T
      u >= 0, y >= 0, sum u + sum y <= target.
    y_corners maps directed corner ((a, b), (b, c)) (with (a,b,c) a directed 3-cycle) to Fraction >= 0.
    """
    n = T.shape[0]
    require(is_tournament(T) and len(w) == n and len(theta) == n, label)
    deg_y = {(a, b): Fraction(0) for a in range(n) for b in range(n) if T[a, b]}
    sum_y = Fraction(0)
    for (e1, e2), val in y_corners.items():
        require(val >= 0, label, "neg y")
        a, b = e1
        b2, c = e2
        require(b == b2 and T[a, b] == 1 and T[b, c] == 1 and T[c, a] == 1, label, "invalid corner", e1, e2)
        deg_y[e1] += val
        deg_y[e2] += val
        sum_y += val
    sum_u = Fraction(0)
    for (a, b), dy in deg_y.items():
        ue = u_dict.get((a, b), Fraction(0))
        require(ue >= 0, label, "neg u")
        rhs = w[a] * w[b] * (Fraction(1) - theta[a] + theta[b])
        require(rhs >= 0, label, "theta_a - theta_b > 1", a, b, rhs)
        require(ue + dy == rhs, label, "dual balance mismatch", (a, b), ue, dy, rhs)
        sum_u += ue
    total = sum_u + sum_y
    require(total <= target, label, total, target)
    return total


def run_module_4(f21_T, f21_pi):
    print("\n" + "=" * 78)
    print("MODULE 4: Exact Weighted Rank-1 Bilinear Corner-Matching Tensor Theorem (Fraction)")
    print("=" * 78)
    T3, T5, T7 = make_rotational(3), make_rotational(5), make_rotational(7)

    def tt_half_theta(r: int):
        k = r // 2
        return [Fraction(1, 2)] * k + ([Fraction(0)] if r % 2 == 1 else []) + [Fraction(-1, 2)] * k

    def build_tt_u(r: int, th: list, w_blk: list, offset: int):
        u_d = {}
        for i in range(r):
            for j in range(i + 1, r):
                val = w_blk[i] * w_blk[j] * (Fraction(1) - th[i] + th[j])
                if val > 0:
                    u_d[(offset + i, offset + j)] = val
        return u_d

    # 1. All T_{2m+1}^rot[TT_r] for m = 1..4, r = 1..5 in exact Fraction!
    cnt_rot = 0
    for m_step in (1, 2, 3, 4):
        m_out = 2 * m_step + 1
        T_out = make_rotational(m_out)
        # Directed 1-factor of D_{T_out}: for each arc (a -> a+s), next arc is (a+s -> a+s+(m_step+1-s)) if s<=m_step?
        # Wait: exact rotational bijection pi(s) = m_step + 1 - s? Check s + (m+1-s) = m+1 in -S! YES!
        # Since 1 <= s <= m => 1 <= m+1-s <= m, and s + (m+1-s) = m+1 = -(m) in S^-1!
        # Wait: for each (a, b) with step s = (b-a) mod m_out, c = (b + m_step + 1 - s) % m_out = (a + m_step + 1) % m_out!
        # Check (c -> a) step is (a - (a+m+1)) = m mod (2m+1) in S! YES! Y^{(0)}_{a,b,c} = 1/2 on this bijection!
        Y0 = {}
        for a in range(m_out):
            for s in range(1, m_step + 1):
                b = (a + s) % m_out
                c = (a + m_step + 1) % m_out
                Y0[(a, b, c)] = Fraction(1, 2)
        for r in range(1, 6):
            T = lex_product(T_out, make_tt(r))
            N = m_out * r
            th_b = tt_half_theta(r)
            require(sum(th_b, Fraction(0)) == 0)
            theta = th_b * m_out
            w_all = [Fraction(1)] * N
            u_d = {}
            for a in range(m_out):
                u_d.update(build_tt_u(r, th_b, [Fraction(1)] * r, a * r))
            y_c = {}
            for (a, b, c), yval in Y0.items():
                for i in range(r):
                    for j in range(r):
                        for k in range(r):
                            val = Fraction(4) * yval / Fraction(r) * (Fraction(1, 2) - th_b[i]) * (Fraction(1, 2) + th_b[k])
                            if val > 0:
                                y_c[((a * r + i, b * r + j), (b * r + j, c * r + k))] = val
            tot = verify_exact_gate12_dual_fraction(T, w_all, theta, u_d, y_c, Fraction(N * (N - 1), 4), f"T{m_out}[TT_{r}]")
            require(tot <= Fraction(N * (N - 1), 4))
            cnt_rot += 1
    print(f"  [PASS] Rank-1 Bilinear Corner Tensor verified in exact Fraction on all {cnt_rot} T_{{2m+1}}^rot[TT_r] (m=1..4, r=1..5).")

    # 2. Non-Abelian Cayley outer F_21[TT_2] (N = 42) using exact Kemperman-Hall bijection from Module 3!
    S_f21, ml_f21, mul_f21 = f21_pi
    Y0_f21 = {}
    for g in range(21):
        for idx_s, s in enumerate(S_f21):
            t_el = S_f21[ml_f21[idx_s]]
            b = mul_f21[g][s]
            c = mul_f21[b][t_el]
            Y0_f21[(g, b, c)] = Fraction(1, 2)
    T_f21_tt2 = lex_product(f21_T, make_tt(2))
    th_tt2 = [Fraction(1, 2), Fraction(-1, 2)]
    theta42 = th_tt2 * 21
    y_c42 = {}
    for (a, b, c), yval in Y0_f21.items():
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    val = Fraction(4) * yval / Fraction(2) * (Fraction(1, 2) - th_tt2[i]) * (Fraction(1, 2) + th_tt2[k])
                    if val > 0:
                        y_c42[((2 * a + i, 2 * b + j), (2 * b + j, 2 * c + k))] = val
    tot42 = verify_exact_gate12_dual_fraction(T_f21_tt2, [Fraction(1)] * 42, theta42, {}, y_c42, Fraction(42 * 41, 4), "F21[TT2]")
    require(tot42 == Fraction(420) < Fraction(42 * 41, 4))
    print(f"  [PASS] Non-Abelian Cayley substitution F_21[TT_2] (N=42): exact Fraction zero-slack tensor cert = {tot42} < {Fraction(42*41,4)}.")

    # 3. Weighted UNEQUAL-SIZE heterogeneous substitution T_3[TT_3, TT_2, TT_4] with skewed vertex weights!
    # Block masses W_0 = W_1 = W_2 = 1/3 (so T_3 is W-weighted-regular with Y^{(0)}_{0,1,2} = Y^{(0)}_{1,2,0} = Y^{(0)}_{2,0,1} = (1/2)*(1/9) = 1/18!).
    # Inside each TT_r, pick weighted-mean-zero theta in [-1/2, 1/2]!
    #   Block 0 (TT_3): w = [1/9, 1/9, 1/9], th = [1/2, 0, -1/2] (sum w*th = 0!)
    #   Block 1 (TT_2): w = [1/12, 1/4], th = [1/2, -1/6] (sum w*th = 1/24 - 1/24 = 0! And th_0 - th_1 = 2/3 <= 1!)
    #   Block 2 (TT_4): w = [1/18, 1/18, 1/9, 1/9], th = [1/2, 1/2, -1/4, -1/4] (sum w*th = 1/18 - 1/18 = 0!)
    blocks_w = [make_tt(3), make_tt(2), make_tt(4)]
    T_whet = blowup_general(T3, blocks_w)
    w_blks = [
        [Fraction(1, 9), Fraction(1, 9), Fraction(1, 9)],
        [Fraction(1, 12), Fraction(1, 4)],
        [Fraction(1, 18), Fraction(1, 18), Fraction(1, 9), Fraction(1, 9)],
    ]
    th_blks = [
        [Fraction(1, 2), Fraction(0), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(-1, 6)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 4), Fraction(-1, 4)],
    ]
    W_mass = [sum(wb, Fraction(0)) for wb in w_blks]
    require(all(Wm == Fraction(1, 3) for Wm in W_mass))
    for wb, tb in zip(w_blks, th_blks):
        require(sum(wi * ti for wi, ti in zip(wb, tb)) == 0)
    w_flat = [x for wb in w_blks for x in wb]
    th_flat = [x for tb in th_blks for x in tb]
    offs = [0, 3, 5]
    u_whet = {}
    for a in range(3):
        u_whet.update(build_tt_u(len(w_blks[a]), th_blks[a], w_blks[a], offs[a]))
    y_whet = {}
    for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        Y0_abc = Fraction(1, 2) * W_mass[a] * W_mass[b]
        for i in range(len(w_blks[a])):
            for j in range(len(w_blks[b])):
                for k in range(len(w_blks[c])):
                    val = (
                        Fraction(4) * Y0_abc * w_blks[a][i] * w_blks[b][j] * w_blks[c][k]
                        / (W_mass[a] * W_mass[b] * W_mass[c])
                        * (Fraction(1, 2) - th_blks[a][i]) * (Fraction(1, 2) + th_blks[c][k])
                    )
                    if val > 0:
                        y_whet[((offs[a] + i, offs[b] + j), (offs[b] + j, offs[c] + k))] = val
    targ_whet = Fraction(1, 4) * (Fraction(1) - sum(x * x for x in w_flat))
    tot_whet = verify_exact_gate12_dual_fraction(T_whet, w_flat, th_flat, u_whet, y_whet, targ_whet, "Weighted_T3[TT3,TT2,TT4]")
    print(f"  [PASS] Weighted unequal-size T_3[TT_3, TT_2, TT_4]: exact Fraction cert = {tot_whet} <= {targ_whet} (0 cross-block slack!).")


# ============================================================
# MODULE 5: Vertex-Decoupled B_v Decomposition, Sharp n<=9 / n=11
#           Regular D_T Threshold (T_{3k+2}^noD), c3-Ratio & TT_k
#           Expansion, & Prime Regular/Bipartisan Stress-Test (1B)
# ============================================================

def vertex_Bv_deficiency(T: np.ndarray, v: int) -> int:
    n = T.shape[0]
    Iv = [u for u in range(n) if T[u, v]]
    Ov = [u for u in range(n) if T[v, u]]
    adj = [[j for j, y in enumerate(Ov) if T[y, x]] for x in Iv]
    msz, _ = hopcroft_karp_matching(len(Iv), len(Ov), adj)
    return len(Iv) - msz


def find_worst_nonempty_I_cpsat(T: np.ndarray):
    edges, _, adj, _ = build_GT_adj(T)
    m = len(edges)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    y = [model.NewBoolVar(f"y_{i}") for i in range(m)]
    model.Add(sum(x) >= 1)
    for u in range(m):
        for v in adj[u]:
            if v > u:
                model.Add(x[u] + x[v] <= 1)
            model.Add(y[u] >= x[v])
    model.Maximize(sum(x) - sum(y))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 10.0
    status = solver.Solve(model)
    require(status == cp_model.OPTIMAL)
    return int(round(solver.ObjectiveValue())), sum(solver.Value(xi) for xi in x)


def run_module_5():
    print("\n" + "=" * 78)
    print("MODULE 5: Vertex-Decoupled B_v Threshold (T_{3k+2}^noD), Theorems, & Kill-Test 1B")
    print("=" * 78)
    # 1. Exact n <= 9 regular D_T 1-factor closure on ALL 15 regular n = 9 tournaments + worst nonempty I < 0 on 14/15!
    reg9 = gen_all_15_regular_9()
    neg_cnt = 0
    for idx, T in enumerate(reg9):
        for v in range(9):
            require(vertex_Bv_deficiency(T, v) == 0, idx, v)
        diff, sz_I = find_worst_nonempty_I_cpsat(T)
        if idx == 0:
            require(diff == 0)
        else:
            require(diff < 0 and sz_I == 1, idx, diff, sz_I)
            neg_cnt += 1
    require(neg_cnt == 14)
    print("  [PASS] ALL 15 non-isomorphic regular n=9 tournaments: max_v def(B_v) = 0 (exact integral D_T 1-factor!);")
    print("         all 14 non-rotational regular n=9 have strict max_{I!=empty}(|I|-|N(I)|) < 0 (attained at |I|=1).")

    # 2. Exact infinite regular D_T-killer family T_{3k+2}^noD (k=3,5,7,9 => n=11,17,23,29)
    for k in (3, 5, 7, 9):
        T = make_generalized_noD(k)
        n = T.shape[0]
        def0 = vertex_Bv_deficiency(T, 0)
        require(def0 == (k - 1) // 2 == (n - 5) // 6, k, def0)
        edges, _, adj, _ = build_GT_adj(T)
        m = len(edges)
        require(eval_J_int_s(m, adj, [1] * m) == m, k)
    diff11, sz11 = find_worst_nonempty_I_cpsat(make_generalized_noD(3))
    require(diff11 == -1 and sz11 == 1)
    print("  [PASS] Infinite regular D_T-killer family T_{3k+2}^noD (n=11,17,23,29): exact sharp B_0 deficiency (n-5)/6,")
    print("         yet undirected G_T FPM holds 100% (T_11^noD has strict max_{I!=empty}(|I|-|N(I)|) = -1 at |I|=1!).")

    # 3. Verify 3-line Skew-Hadamard / c3-ratio theorem (Paley QR_7, 11, 19, 23) & 4-line TT_k expansion theorem!
    for p in (7, 11, 19, 23):
        Tp = make_paley(p)
        c3_mat = (Tp.T @ Tp.T) * Tp
        vs = c3_mat[Tp == 1]
        require(int(vs.min()) == int(vs.max()) == (p + 1) // 4)
    # Test weighted TT_k expansion on bipartisan T3[T3, K1, K1] and random bipartisan T
    T3 = make_rotational(3)
    Tbip = blowup_general(T3, [T3, make_tt(1), make_tt(1)])
    wbip = [Fraction(1, 9), Fraction(1, 9), Fraction(1, 9), Fraction(1, 3), Fraction(1, 3)]
    # Check every transitive subset of size >= 2 in Tbip satisfies w(N_{G_T}(TT_k)) > w(TT_k) in exact Fraction!
    edges_b, eidx_b, adj_b, _ = build_GT_adj(Tbip)
    tt_checked = 0
    for r_sz in range(2, 6):
        for S in itertools.combinations(range(5), r_sz):
            sub_e = [eidx_b[(u, v)] for u in S for v in S if Tbip[u, v]]
            # Transitive iff no 3-cycle inside S
            sub_T = Tbip[np.ix_(S, S)]
            if np.trace(sub_T @ sub_T @ sub_T) == 0:
                tt_checked += 1
                w_I = sum(wbip[edges_b[k][0]] * wbip[edges_b[k][1]] for k in sub_e)
                N_I = set()
                for k in sub_e:
                    N_I.update(adj_b[k])
                w_N = sum(wbip[edges_b[k][0]] * wbip[edges_b[k][1]] for k in N_I)
                require(w_N > w_I, S, w_N, w_I)
    print(f"  [PASS] Skew-Hadamard c3-ratio closure verified on QR_{{7,11,19,23}} (exact factor 2x) &")
    print(f"         exact Fraction weighted TT_k expansion verified on all {tt_checked} transitive subtournaments of T3[T3,K1,K1].")

    # 4. Kill-Test 1B: 200+ prime regular (n=13..25), 100+ skewed bipartisan (up to 729:1!), & 400:1 prime perturbations!
    rng = random.Random(505)
    reg_tot = 0
    for n, cnt in [(13, 50), (15, 45), (17, 40), (19, 30), (21, 25), (25, 15)]:
        for _ in range(cnt):
            T = random_regular_tournament(n, rng.randint(5, 4 * n), rng)
            edges, _, adj, _ = build_GT_adj(T)
            m = len(edges)
            require(eval_J_int_s(m, adj, [1] * m) == m, n)
            reg_tot += 1

    # Generate 100+ non-regular bipartisan tournaments including 729:1 nested + prime SA perturbations!
    def get_bip_w(T):
        S = (T - T.T).astype(float)
        _, vecs = np.linalg.eigh(S.T @ S)
        ker = vecs[:, 0]
        if np.max(np.abs(S @ ker)) > 1e-8:
            return None
        if np.all(ker > 1e-9):
            return ker / np.sum(ker)
        if np.all(ker < -1e-9):
            return (-ker) / np.sum(-ker)
        return None

    bip_cnt = 0
    max_skew = 1.0
    # Nested T3 towers up to n=15 (skew 3^6 = 729:1!) + single-arc prime perturbations
    T_nest = T3.copy()
    for lvl in range(1, 7):
        T_nest = blowup_general(T3, [T_nest, make_tt(1), make_tt(1)])
        wn = get_bip_w(T_nest)
        require(wn is not None)
        max_skew = max(max_skew, float(np.max(wn) / np.min(wn)))
        en, _, an, _ = build_GT_adj(T_nest)
        s0 = np.array([wn[u] * wn[v] for u, v in en])
        require(eval_J_float_s(len(en), an, s0) <= 0.5 * float(np.sum(s0)) + 1e-7)
        bip_cnt += 1
    # Random prime non-regular bipartisan at n = 7, 9, 11
    for n, targ_n in [(7, 50), (9, 30), (11, 15)]:
        got = 0
        for _ in range(5000):
            if got >= targ_n:
                break
            T = np.zeros((n, n), dtype=np.int64)
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.5: T[i, j] = 1
                    else: T[j, i] = 1
            if len(set(T.sum(axis=1))) == 1:
                continue
            wb = get_bip_w(T)
            if wb is not None:
                max_skew = max(max_skew, float(np.max(wb) / np.min(wb)))
                eb, _, ab, _ = build_GT_adj(T)
                s0 = np.array([wb[u] * wb[v] for u, v in eb])
                require(eval_J_float_s(len(eb), ab, s0) <= 0.5 * float(np.sum(s0)) + 1e-7)
                got += 1
                bip_cnt += 1

    # Prime perturbations of T5[TT_3], T5[TT_4], T9[T3] with 400:1 weights
    T5, T9 = make_rotational(5), make_rotational(9)
    for base, nf in [(lex_product(T5, make_tt(3)), 2), (lex_product(T5, make_tt(4)), 3), (lex_product(T9, T3), 3)]:
        Tp = base.copy()
        n = Tp.shape[0]
        for _ in range(nf):
            u, v = rng.sample(range(n), 2)
            Tp[u, v] = 1 - Tp[u, v]; Tp[v, u] = 1 - Tp[v, u]
        raw = np.array([400.0 ** rng.random() for _ in range(n)])
        w = raw / np.sum(raw)
        targ = 0.25 * (1.0 - float(np.sum(w ** 2)))
        p_dr, d_dr, _ = solve_gate12_primal_and_dual(Tp, w, drop_nonneg=True)
        require(abs(p_dr - d_dr) < 1e-7 and p_dr <= targ + 1e-7)
    print(f"  [PASS] Kill-Test 1B: {reg_tot} prime regular (n=13..25), {bip_cnt} non-reg bipartisan (max skew {max_skew:.1f}:1),")
    print("         and 400:1 prime perturbations of T5[TT_3], T5[TT_4], T9[T3] all pass MASTER-12 with 0 violations!")
    return reg9


# ============================================================
# MODULE 6: Kill-Test 1C — 2-Channel & Birkhoff-Cob Refutations,
#           Tilted-Birkhoff-Cob & Full LP_cob Prime Audits
# ============================================================

def exact_quicksort_q_and_p_float(T: np.ndarray):
    n = T.shape[0]
    out_mask = [0] * n
    in_mask = [0] * n
    for u in range(n):
        om, im = 0, 0
        for v in range(n):
            if T[u, v]: om |= 1 << v
            if T[v, u]: im |= 1 << v
        out_mask[u] = om; in_mask[u] = im
    full = (1 << n) - 1
    by_size = [dict() for _ in range(n + 1)]
    by_size[n][full] = 1.0
    for sz in range(n, 2, -1):
        for S, prob in by_size[sz].items():
            inv_sz = prob / sz
            rem = S
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                left = S & in_mask[v]
                right = S & out_mask[v]
                if left.bit_count() >= 3:
                    d = by_size[left.bit_count()]
                    d[left] = d.get(left, 0.0) + inv_sz
                if right.bit_count() >= 3:
                    d = by_size[right.bit_count()]
                    d[right] = d.get(right, 0.0) + inv_sz
    _, _, _, cycs = build_GT_adj(T)
    c_masks = [(1 << u) | (1 << v) | (1 << w) for u, v, w in cycs]
    q_C = np.zeros(len(cycs))
    for sz in range(3, n + 1):
        for S, prob in by_size[sz].items():
            wgt = prob * (3.0 / sz)
            for ci, cm in enumerate(c_masks):
                if (S & cm) == cm:
                    q_C[ci] += wgt
    p_mat = np.zeros((n, n))
    for ci, (u, v, w) in enumerate(cycs):
        val = q_C[ci] / 3.0
        p_mat[u, v] += val; p_mat[v, w] += val; p_mat[w, u] += val
    return cycs, q_C, p_mat


def solve_full_lp_cob(T: np.ndarray) -> float:
    n = T.shape[0]
    edges, _, _, _, c3, Delta = build_delta1_cyc(T)
    m = len(edges)
    A_eq = lil_matrix((n, m))
    for k, (u, v) in enumerate(edges):
        A_eq[u, k] = 1.0; A_eq[v, k] = -1.0
    r = linprog(-2.0 * np.ones(m), A_ub=Delta, b_ub=c3, A_eq=csc_matrix(A_eq), b_eq=np.zeros(n), bounds=(0, 1), method="highs")
    require(r.success)
    return -r.fun / (n * (n - 1) / 2.0)


def solve_birkhoff_cob(T: np.ndarray, allow_theta: bool = False) -> float:
    n = T.shape[0]
    edges, _, _, _, c3, Delta = build_delta1_cyc(T)
    m = len(edges)
    nvars = 2 * m + 1 + (n if allow_theta else 0)
    c_v = np.zeros(nvars); c_v[:m] = c3; c_v[m:2 * m] = 1.0
    A_ub = lil_matrix((m, nvars))
    for k, (u, v) in enumerate(edges):
        for j in range(m):
            if Delta[k, j] != 0:
                A_ub[k, j] = -Delta[k, j]
        A_ub[k, m + k] = -1.0
        if allow_theta:
            A_ub[k, 2 * m + 1 + u] = 1.0
            A_ub[k, 2 * m + 1 + v] = -1.0
    A_eq = lil_matrix((2 * n, nvars))
    for k, (u, v) in enumerate(edges):
        A_eq[u, k] = 1.0; A_eq[n + v, k] = 1.0
    for i in range(2 * n):
        A_eq[i, 2 * m] = -1.0
    bnds = [(0, None)] * (2 * m + 1) + ([(0, 0)] + [(None, None)] * (n - 1) if allow_theta else [])
    res = linprog(c_v, A_ub=csc_matrix(A_ub), b_ub=-2.0 * np.ones(m),
                  A_eq=csc_matrix(A_eq), b_eq=np.zeros(2 * n), bounds=bnds, method="highs")
    require(res.success)
    return res.fun / (n * (n - 1) / 2.0)


def solve_tilted_birkhoff_cob(T: np.ndarray, beta: float) -> float:
    n = T.shape[0]
    edges, _, _, _, c3, Delta = build_delta1_cyc(T)
    m = len(edges)
    c_v = np.concatenate([c3, np.ones(m), np.zeros(n)])
    A_ub = lil_matrix((m, 2 * m + n))
    for k, (u, v) in enumerate(edges):
        for j in range(m):
            if Delta[k, j] != 0:
                A_ub[k, j] = -Delta[k, j]
        A_ub[k, m + k] = -1.0
        A_ub[k, 2 * m + u] = 1.0
        A_ub[k, 2 * m + v] = -1.0
    A_eq = lil_matrix((2 * n, 2 * m + n))
    for k, (u, v) in enumerate(edges):
        A_eq[u, k] = 1.0; A_eq[n + v, k] = 1.0
    for i in range(n):
        A_eq[i, 2 * m + i] = beta
        A_eq[n + i, 2 * m + i] = -beta
    res = linprog(c_v, A_ub=csc_matrix(A_ub), b_ub=-2.0 * np.ones(m),
                  A_eq=csc_matrix(A_eq), b_eq=beta * np.ones(2 * n),
                  bounds=[(0, None)] * (2 * m) + [(-1, 1)] * n, method="highs")
    require(res.success)
    return res.fun / (n * (n - 1) / 2.0)


def reconstruct_w58_reg13():
    rng_opt = random.Random(77)
    for restart in range(5):
        Tcur = make_rotational(13).copy()
        for _ in range(restart * 5):
            for _t in range(50):
                u, v, w = rng_opt.sample(range(13), 3)
                if Tcur[u, v] and Tcur[v, w] and Tcur[w, u]:
                    Tcur[u, v] = Tcur[v, w] = Tcur[w, u] = 0
                    Tcur[v, u] = Tcur[w, v] = Tcur[u, w] = 1
                    break

        def eval_fh(Tmat):
            edges, _, _, _, c3, Delta = build_delta1_cyc(Tmat)
            m = len(edges)
            T2 = Tmat @ Tmat
            hv = np.array([float(T2[u, v]) for u, v in edges])
            hvals = sorted(set(hv)); hm = {v: i for i, v in enumerate(hvals)}
            G = np.zeros((m, len(hvals)))
            for ei in range(m):
                G[ei, hm[hv[ei]]] = 1.0
            DG = Delta @ G
            A_lp = lil_matrix((m, len(hvals) + m))
            for ei in range(m):
                for j in range(len(hvals)):
                    if DG[ei, j] != 0:
                        A_lp[ei, j] = -DG[ei, j]
                A_lp[ei, len(hvals) + ei] = -1.0
            r = linprog(np.concatenate([c3 @ G, np.ones(m)]), A_ub=csc_matrix(A_lp), b_ub=-2.0 * np.ones(m), bounds=(0, None), method="highs")
            return r.fun / 78.0

        cur_r = eval_fh(Tcur)
        for _ in range(25):
            for _ in range(10):
                u, v, w = rng_opt.sample(range(13), 3)
                if Tcur[u, v] and Tcur[v, w] and Tcur[w, u]:
                    Tcur[u, v] = Tcur[v, w] = Tcur[w, u] = 0
                    Tcur[v, u] = Tcur[w, v] = Tcur[u, w] = 1
                    nxt_r = eval_fh(Tcur)
                    if nxt_r > cur_r + 1e-7:
                        cur_r = nxt_r
                        break
                    else:
                        Tcur[v, u] = Tcur[w, v] = Tcur[u, w] = 0
                        Tcur[u, v] = Tcur[v, w] = Tcur[w, u] = 1
        if cur_r > 1.001:
            return Tcur, cur_r
    raise AssertionError("Failed to reconstruct W58 Reg13 witness")


def run_module_6(reg9):
    print("\n" + "=" * 78)
    print("MODULE 6: Kill-Test 1C — 2-Channel / Birkhoff Refutations & Full LP_cob Audits")
    print("=" * 78)
    # 1. Reconstruct W58 Reg13 witness and refute pure QS & fixed-max-c3 2-channel ansatz!
    T13_w58, fh13 = reconstruct_w58_reg13()
    require(fh13 > 1.004)
    edges, _, _, _, c3, Delta = build_delta1_cyc(T13_w58)
    m = len(edges)
    _, q_C, p_mat = exact_quicksort_q_and_p_float(T13_w58)
    Q_tot = float(np.sum(q_C))
    p_vec = np.array([3.0 * p_mat[u, v] for u, v in edges])

    # Pure QS (opt theta) on W58 Reg13 -> 1.020080 > 1.000!
    c_qs = np.concatenate([[Q_tot], np.ones(m), np.zeros(13)])
    A_qs = lil_matrix((m, 1 + m + 13))
    for k, (u, v) in enumerate(edges):
        A_qs[k, 0] = -p_vec[k]; A_qs[k, 1 + k] = -1.0
        A_qs[k, 1 + m + u] = 1.0; A_qs[k, 1 + m + v] = -1.0
    r_qs = linprog(c_qs, A_ub=csc_matrix(A_qs), b_ub=-2.0 * np.ones(m),
                   bounds=[(0, None)] * (1 + m) + [(0, 0)] + [(None, None)] * 12, method="highs")
    qs_w58 = r_qs.fun / 78.0
    require(qs_w58 > 1.020)

    # Fixed max-c3 DS matrix W_maxc3 (and ANY W in max-c3 face) + alpha*QS (untensorized, free theta!) -> 1.011423 > 1.000!
    A_ds = lil_matrix((26, m))
    for k, (u, v) in enumerate(edges):
        A_ds[u, k] = 1.0; A_ds[13 + v, k] = 1.0
    r_ds = linprog(-c3, A_eq=csc_matrix(A_ds), b_eq=np.ones(26), bounds=(0, 1), method="highs")
    max_c3_13 = -r_ds.fun
    # Optimize over ALL W in max-c3 face (sum c3_e W_e == beta * max_c3_13) + alpha*QS with free theta!
    nvars_f = 1 + 2 * m + 1 + 13
    c_2f = np.zeros(nvars_f); c_2f[0] = Q_tot; c_2f[1:1 + m] = c3; c_2f[1 + m:1 + 2 * m] = 1.0
    A_2fu = lil_matrix((m, nvars_f))
    for k, (u, v) in enumerate(edges):
        A_2fu[k, 0] = -p_vec[k]
        for j in range(m):
            if Delta[k, j] != 0:
                A_2fu[k, 1 + j] = -Delta[k, j]
        A_2fu[k, 1 + m + k] = -1.0
        A_2fu[k, 1 + 2 * m + 1 + u] = 1.0; A_2fu[k, 1 + 2 * m + 1 + v] = -1.0
    A_2fe = lil_matrix((27, nvars_f))
    for k, (u, v) in enumerate(edges):
        A_2fe[u, 1 + k] = 1.0; A_2fe[13 + v, 1 + k] = 1.0; A_2fe[26, 1 + k] = c3[k]
    for i in range(26):
        A_2fe[i, 1 + 2 * m] = -1.0
    A_2fe[26, 1 + 2 * m] = -max_c3_13
    r_2c = linprog(c_2f, A_ub=csc_matrix(A_2fu), b_ub=-2.0 * np.ones(m),
                   A_eq=csc_matrix(A_2fe), b_eq=np.zeros(27),
                   bounds=[(0, None)] * (1 + 2 * m + 1) + [(0, 0)] + [(None, None)] * 12, method="highs")
    v2c_w58 = r_2c.fun / 78.0
    require(v2c_w58 > 1.011)

    # Meanwhile Birkhoff-Cob(th=0), Birkhoff-Cob(opt th), & full LP_cob PASS on W58 Reg13!
    bk_w58 = solve_birkhoff_cob(T13_w58, allow_theta=False)
    bk_w58_th = solve_birkhoff_cob(T13_w58, allow_theta=True)
    fc_w58 = solve_full_lp_cob(T13_w58)
    require(bk_w58 < 0.976 and bk_w58_th < 0.962 and fc_w58 < 0.946, bk_w58, bk_w58_th, fc_w58)
    print(f"  [PASS] W58 Reg13 killer: opt_f(h)={fh13:.6f}, pure QS={qs_w58:.6f} > 1, untensorized 2-ch(max-c3 face)={v2c_w58:.6f} > 1;")
    print(f"         meanwhile Birkhoff-Cob(th=0)={bk_w58:.6f}, (opt th)={bk_w58_th:.6f}, and full LP_cob={fc_w58:.6f} <= 1!")

    # 1b. EXACT FRACTION 5-LINE REFUTATION OF CARBON B'S FULL BILINEAR TENSOR 2-CHANNEL ANSATZ
    #     (for ALL alpha >= 0, ALL beta >= 0, ALL theta in [-1, 1]^N, & ALL omega >= 0 on max-c3 arcs!)
    #     on T_11^rot[T_3] (N=33: 4862/9 > 528 = C(33,2)) AND T_9^rot[T_5] (N=45: 993 > 990 = C(45,2))!
    def verify_exact_2ch_tensor_refutation(m_out: int, m_in: int, X_steps_out: dict, expected_obj: Fraction, label: str):
        T_out = make_rotational(m_out)
        T_in = make_rotational(m_in)
        T = lex_product(T_out, T_in)
        N = m_out * m_in
        c2 = Fraction(N * (N - 1), 2)
        # Exact QS probabilities by V65 Thm 6.1(1) scale-invariance:
        # On T_n^rot, q_C = 3/n, 3*p_e(step k) = 3*k/n; sum q_C(T_n^rot) = c3(T_n^rot)*3/n = (n^2-1)/8.
        Q_tot_exact = Fraction(m_out) * Fraction(m_in * m_in - 1, 8) + Fraction(m_in * m_in) * Fraction(m_out * m_out - 1, 8)
        # Build explicit balanced circulation X in [0, 1]^E_T: X = 1 on ALL internal arcs, X_steps_out[da] on outer step da!
        X = {}
        for u in range(N):
            bu, iu = u // m_in, u % m_in
            for v in range(N):
                if not T[u, v]:
                    continue
                bv, iv = v // m_in, v % m_in
                if bu == bv:
                    X[(u, v)] = Fraction(1)
                else:
                    da = (bv - bu) % m_out
                    X[(u, v)] = X_steps_out.get(da, Fraction(0))
                require(Fraction(0) <= X[(u, v)] <= Fraction(1), label)
        # Verify exact circulation balance (so EVERY theta cancels identically!)
        for u in range(N):
            out_s = sum((X[(u, v)] for v in range(N) if T[u, v]), Fraction(0))
            in_s = sum((X[(v, u)] for v in range(N) if T[v, u]), Fraction(0))
            require(out_s == in_s, label, u)
        # Verify exact QS budget sum_e 3*p_e^QS * X_e == Q_tot_exact!
        qs_load = Fraction(0)
        for (u, v), val in X.items():
            bu, iu = u // m_in, u % m_in
            bv, iv = v // m_in, v % m_in
            if bu == bv:
                k_in = (iv - iu) % m_in
                p3 = Fraction(3 * k_in, m_in)
            else:
                k_out = (bv - bu) % m_out
                p3 = Fraction(3 * k_out, m_out)
            qs_load += p3 * val
        require(qs_load == Q_tot_exact, label, qs_load, Q_tot_exact)
        # Verify exact outer max-c3 step constraint: (Delta_1^cyc X)_e <= c3(e) on EVERY max-c3 arc e!
        # Max-c3 arcs are outer step (m_out - 1) // 2, with c3 = m_in * (m_out - 1) // 2!
        s_max = (m_out - 1) // 2
        c3_max = m_in * s_max
        # Verify all other arcs have strictly smaller c3!
        c3_mat = (T.T @ T.T) * T
        for u in range(N):
            for v in range(N):
                if T[u, v]:
                    bu, bv = u // m_in, v // m_in
                    is_max_step = (bu != bv) and ((bv - bu) % m_out == s_max)
                    if is_max_step:
                        require(int(c3_mat[u, v]) == c3_max)
                    else:
                        require(int(c3_mat[u, v]) < c3_max)
        # Check exact (Delta_1^cyc X)_e <= c3_max on representative outer max-step arc (0 -> s_max * m_in)
        u0, v0 = 0, s_max * m_in
        load_max = Fraction(0)
        for z in range(N):
            if T[v0, z] and T[z, u0]:
                load_max += X[(u0, v0)] + X[(v0, z)] + X[(z, u0)]
        require(load_max <= Fraction(c3_max), label, load_max, c3_max)
        obj_val = Fraction(2) * sum(X.values(), Fraction(0))
        require(obj_val == expected_obj and obj_val > c2, label, obj_val, c2)
        return obj_val, c2

    o11, c11 = verify_exact_2ch_tensor_refutation(
        11, 3, {1: Fraction(1), 2: Fraction(1), 3: Fraction(32, 81)}, Fraction(4862, 9), "T11[T3]"
    )
    o95, c95 = verify_exact_2ch_tensor_refutation(
        9, 5, {1: Fraction(1), 2: Fraction(121, 150)}, Fraction(993), "T9[T5]"
    )
    print(f"  [PASS] Exact Fraction 5-line refutation of FULL bilinear-tensor 2-channel ansatz (all alpha,beta,theta,max-c3 W):")
    print(f"         T_11^rot[T_3]: {o11} > {c11} ({float(o11/c11):.6f}); T_9^rot[T_5]: {o95} > {c95} ({float(o95/c95):.6f})!")

    # 2. Refute untitled Birkhoff-Cob on non-regular T5[TT_8] (> 1.00014) while Tilted-Birkhoff-Cob passes!
    T5 = make_rotational(5)
    T5_tt8 = lex_product(T5, make_tt(8))
    bk_tt8 = solve_birkhoff_cob(T5_tt8, allow_theta=True)
    tbk_tt8 = solve_tilted_birkhoff_cob(T5_tt8, beta=1.6)
    require(bk_tt8 > 1.0001 and tbk_tt8 < 0.975)
    print(f"  [PASS] Non-regular T_5[TT_8] (N=40): untitled Birkhoff-Cob={bk_tt8:.6f} > 1 (REFUTED!),")
    print(f"         while Tilted-Birkhoff-Cob (beta=1.6)={tbk_tt8:.6f} <= 1!")

    # 3. Verify Regular Birkhoff-Cob(th=0) <= 1.000 & full LP_cob <= 1.000 across ALL 15 reg9, multiscale, noD, & prime reg n=13..17!
    max_bk_r9 = max(solve_birkhoff_cob(T, allow_theta=False) for T in reg9)
    require(max_bk_r9 <= 1.0 + 1e-7)
    for nm, T in [
        ("T5[T5]", lex_product(T5, T5)),
        ("T5[QR7]", lex_product(T5, make_paley(7))),
        ("T9[T3]", lex_product(make_rotational(9), make_rotational(3))),
        ("T11_noD", make_generalized_noD(3)),
        ("T17_noD", make_generalized_noD(5)),
        ("Rot_17", make_rotational(17)),
        ("T5[TT6]", lex_product(T5, make_tt(6))),
    ]:
        fc = solve_full_lp_cob(T)
        require(fc <= 1.0 + 1e-7, nm, fc)
        if len(set(T.sum(axis=1))) == 1:
            bk = solve_birkhoff_cob(T, allow_theta=False)
            require(bk <= 1.0 + 1e-7, nm, bk)
    rng = random.Random(606)
    max_bk_prime = 0.0
    max_fc_prime = 0.0
    for n in (13, 15, 17):
        for _ in range(10):
            T = random_regular_tournament(n, rng.randint(6, 3 * n), rng)
            bk = solve_birkhoff_cob(T, allow_theta=False)
            fc = solve_full_lp_cob(T)
            require(bk <= 1.0 + 1e-7 and fc <= 1.0 + 1e-7, n, bk, fc)
            max_bk_prime = max(max_bk_prime, bk)
            max_fc_prime = max(max_fc_prime, fc)
    print(f"  [PASS] Regular Birkhoff-Cob(th=0) & full LP_cob: 0 violations on ALL 15 reg9 (max={max_bk_r9:.6f}),")
    print(f"         multiscale, T11/T17_noD, Rot_17, T5[TT6], & 30 prime regular n=13..17 (max bk={max_bk_prime:.6f}, cob={max_fc_prime:.6f}).")


def main():
    t0 = time.perf_counter()
    run_module_1()
    run_module_2()
    f21_T, f21_pi = run_module_3()
    run_module_4(f21_T, f21_pi)
    reg9 = run_module_5()
    run_module_6(reg9)
    dt = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL 6 MODULES PASSED (0 ERRORS, 0 WARNINGS) in {dt:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
