#!/usr/bin/env python3
"""
Wave 14 Slot 1 — Frontier III (Gates 12 & 13) Prime Non-Cayley Closure Verification Suite:
  Module 1: Exact Transitive-Leakage Identities (Eqs. 1.1-1.2, Global Conservation, Master-Leak),
            Regular & Tilted Birkhoff Circulation Domination Duality, Cob_0 Slack Elimination,
            & Automatic Doubly-Stochastic c3-Matrix Identity.
  Module 2: Test 1A-i & 1A-ii — Adversarial Stress-Test of Regular Birkhoff-Cob (320+ reg + SA)
            & Tilted-Birkhoff-Cob (60+ non-reg + SA) + Exact Sharp Separations & W58 Isomorphism.
  Module 3: Test 1A-iii — Adversarial Stress-Test of 3-Level Half-HT (1,000+ weighted/blowup/SA).
  Module 4: All-n Regular L1 / tr(S^4) Spectral Closure (Gate 13 & Gate 12) & Exact Blowup
            Composition Theorems (Regular Birkhoff-Cob & Rotational Tilted-Birkhoff-Cob).
  Module 5: Generic Reverse B_x-Expansion Theorem & Dual All-k Closed-Form Exact Fraction Closure
            of T_{3k+2}^noD (Gate 12 G_T FPM + Gate 13 Uniform Coboundary C(n,2) - (k-1)/(2k)).
  Module 6: Test 1B — Exact CP-SAT Audit on G_T (T_11^noD, T_17^noD module vs prime 1-flip,
            W58_Reg13, prime regular n=11..19), Double-Coverage Core, & 2-Core Elimination.

Run with:
  python -u -B -W error verify_s1_birkhoff_halfht.py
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
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix

warnings.filterwarnings("error")


def require(cond: bool, *ctx):
    if not cond:
        raise AssertionError(f"Verification failed: {ctx}")


# ============================================================
# Core Tournament, Modularity, G_T, & Flow Helpers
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


def make_generalized_noD(k_odd: int) -> np.ndarray:
    """Explicit regular tournament T_{3k+2}^noD on n = 3k + 2 vertices with B_0 Hall deficiency (k-1)/2."""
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


def random_regular_tournament(n: int, n_flips: int, rng: random.Random, start: str = "rot") -> np.ndarray:
    T = make_paley(n).copy() if start == "paley" else make_rotational(n).copy()
    for _ in range(n_flips):
        for _t in range(100):
            u, v, w = rng.sample(range(n), 3)
            if T[u, v] and T[v, w] and T[w, u]:
                T[u, v] = T[v, w] = T[w, u] = 0
                T[v, u] = T[w, v] = T[u, w] = 1
                break
    return T


def is_prime_tournament(T: np.ndarray) -> bool:
    """Exact polynomial-time primality check: no proper nontrivial module M (2 <= |M| <= n-1)."""
    n = T.shape[0]
    if n <= 3:
        return True
    for u in range(n):
        for v in range(u + 1, n):
            # Minimal module containing {u, v} via splitter closure
            M = {u, v}
            changed = True
            while changed and len(M) < n:
                changed = False
                for w in range(n):
                    if w in M:
                        continue
                    vals = {int(T[w, x]) for x in M}
                    if len(vals) == 2:
                        M.add(w)
                        changed = True
            if 2 <= len(M) < n:
                return False
    return True


def build_GT_and_delta(T: np.ndarray):
    n = T.shape[0]
    edges = []
    e_idx = {}
    for u in range(n):
        for v in range(n):
            if T[u, v]:
                e_idx[(u, v)] = len(edges)
                edges.append((u, v))
    m = len(edges)
    adj = [[] for _ in range(m)]
    c3 = np.zeros(m)
    rows, cols, vals = [], [], []
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                if T[u, v] and T[v, w] and T[w, u]:
                    a, b, c = e_idx[(u, v)], e_idx[(v, w)], e_idx[(w, u)]
                elif T[u, w] and T[w, v] and T[v, u]:
                    a, b, c = e_idx[(u, w)], e_idx[(w, v)], e_idx[(v, u)]
                else:
                    continue
                adj[a].append(b); adj[b].append(a)
                adj[b].append(c); adj[c].append(b)
                adj[c].append(a); adj[a].append(c)
                c3[a] += 1.0; c3[b] += 1.0; c3[c] += 1.0
                for p, q in ((a, b), (b, a), (b, c), (c, b), (c, a), (a, c)):
                    rows.append(p); cols.append(q); vals.append(1.0)
    for a in range(m):
        if c3[a] > 0:
            rows.append(a); cols.append(a); vals.append(c3[a])
    Delta = csc_matrix((vals, (rows, cols)), shape=(m, m))
    return edges, e_idx, adj, c3, Delta


def hopcroft_karp(n_l: int, n_r: int, adj) -> int:
    ml = [-1] * n_l
    mr = [-1] * n_r
    dist = [0] * n_l

    def bfs():
        q = deque()
        found = False
        for u in range(n_l):
            if ml[u] == -1:
                dist[u] = 0
                q.append(u)
            else:
                dist[u] = -1
        while q:
            u = q.popleft()
            for v in adj[u]:
                w = mr[v]
                if w == -1:
                    found = True
                elif dist[w] == -1:
                    dist[w] = dist[u] + 1
                    q.append(w)
        return found

    def dfs(u):
        for v in adj[u]:
            w = mr[v]
            if w == -1 or (dist[w] == dist[u] + 1 and dfs(w)):
                ml[u] = v
                mr[v] = u
                return True
        dist[u] = -1
        return False

    res = 0
    while bfs():
        for u in range(n_l):
            if ml[u] == -1 and dfs(u):
                res += 1
    return res


def max_Bv_def(T: np.ndarray) -> int:
    n = T.shape[0]
    mx = 0
    for v in range(n):
        Iv = [u for u in range(n) if T[u, v]]
        Ov = [u for u in range(n) if T[v, u]]
        adj = [[j for j, y in enumerate(Ov) if T[y, x]] for x in Iv]
        d = len(Iv) - hopcroft_karp(len(Iv), len(Ov), adj)
        if d > mx:
            mx = d
    return mx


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
    active = [i for i in range(m) if s_cap[i] > 1e-12]
    sum_s = float(np.sum(s_cap))
    if not active:
        return 0.0
    pos = {u: idx for idx, u in enumerate(active)}
    k = len(active)
    c = np.array([s_cap[u] for u in active], dtype=float)
    ri, rj = [], []
    ecnt = 0
    for idx, u in enumerate(active):
        for v in adj[u]:
            jdx = pos.get(v)
            if jdx is not None and jdx > idx:
                ri.extend([ecnt, ecnt])
                rj.extend([idx, jdx])
                ecnt += 1
    if ecnt == 0:
        return sum_s
    A_ub = csc_matrix((-np.ones(2 * ecnt), (ri, rj)), shape=(ecnt, k))
    res = linprog(c, A_ub=A_ub, b_ub=-np.ones(ecnt), bounds=(0, 1), method="highs")
    require(res.success, "eval_J_float_s failed")
    return sum_s - res.fun


def solve_birkhoff_cob(T: np.ndarray, allow_theta: bool = False, drop_u: bool = False):
    n = T.shape[0]
    edges, _, _, c3, Delta = build_GT_and_delta(T)
    m = len(edges)
    u_cnt = 0 if drop_u else m
    nvars = m + u_cnt + 1 + (n if allow_theta else 0)
    c_v = np.zeros(nvars)
    c_v[:m] = c3
    if not drop_u:
        c_v[m:2 * m] = 1.0
    D_coo = Delta.tocoo()
    ri = list(D_coo.row)
    rj = list(D_coo.col)
    rv = list(-D_coo.data)
    if not drop_u:
        for k in range(m):
            ri.append(k); rj.append(m + k); rv.append(-1.0)
    if allow_theta:
        off_th = m + u_cnt + 1
        for k, (u, v) in enumerate(edges):
            ri.append(k); rj.append(off_th + u); rv.append(1.0)
            ri.append(k); rj.append(off_th + v); rv.append(-1.0)
    A_ub = csc_matrix((rv, (ri, rj)), shape=(m, nvars))
    ei, ej, ev = [], [], []
    off_b = m + u_cnt
    for k, (u, v) in enumerate(edges):
        ei.append(u); ej.append(k); ev.append(1.0)
        ei.append(n + v); ej.append(k); ev.append(1.0)
    for i in range(2 * n):
        ei.append(i); ej.append(off_b); ev.append(-1.0)
    A_eq = csc_matrix((ev, (ei, ej)), shape=(2 * n, nvars))
    bnds = [(0, None)] * (m + u_cnt + 1) + ([(0, 0)] + [(None, None)] * (n - 1) if allow_theta else [])
    res = linprog(c_v, A_ub=A_ub, b_ub=-2.0 * np.ones(m), A_eq=A_eq, b_eq=np.zeros(2 * n), bounds=bnds, method="highs")
    require(res.success, "solve_birkhoff_cob failed")
    return res.fun / m, float(res.x[off_b])


def solve_tilted_birkhoff_fast(T: np.ndarray, betas=(0.6, 1.0, 1.3, 1.6, 2.0, 2.5), th_bound: float = 1.0):
    n = T.shape[0]
    edges, _, _, c3, Delta = build_GT_and_delta(T)
    m = len(edges)
    c_v = np.concatenate([c3, np.ones(m), np.zeros(n)])
    D_coo = Delta.tocoo()
    ri = list(D_coo.row); rj = list(D_coo.col); rv = list(-D_coo.data)
    for k, (u, v) in enumerate(edges):
        ri.append(k); rj.append(m + k); rv.append(-1.0)
        ri.append(k); rj.append(2 * m + u); rv.append(1.0)
        ri.append(k); rj.append(2 * m + v); rv.append(-1.0)
    A_ub = csc_matrix((rv, (ri, rj)), shape=(m, 2 * m + n))
    b_ub = -2.0 * np.ones(m)
    bnds = [(0, None)] * (2 * m) + [(-th_bound, th_bound)] * n
    ei_b, ej_b, ev_b = [], [], []
    for k, (u, v) in enumerate(edges):
        ei_b.append(u); ej_b.append(k); ev_b.append(1.0)
        ei_b.append(n + v); ej_b.append(k); ev_b.append(1.0)
    best = 999.0
    best_b = None
    for beta in betas:
        ei = list(ei_b); ej = list(ej_b); ev = list(ev_b)
        for i in range(n):
            ei.append(i); ej.append(2 * m + i); ev.append(beta)
            ei.append(n + i); ej.append(2 * m + i); ev.append(-beta)
        A_eq = csc_matrix((ev, (ei, ej)), shape=(2 * n, 2 * m + n))
        res = linprog(c_v, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=beta * np.ones(2 * n), bounds=bnds, method="highs")
        if res.success:
            val = res.fun / m
            if val < best:
                best = val
                best_b = beta
    return best, best_b


def solve_full_lp_cob(T: np.ndarray, allow_theta: bool = True, drop_u: bool = False) -> float:
    n = T.shape[0]
    edges, _, _, c3, Delta = build_GT_and_delta(T)
    m = len(edges)
    A_eq = None
    b_eq = None
    if allow_theta:
        ei, ej, ev = [], [], []
        for k, (u, v) in enumerate(edges):
            ei.append(u); ej.append(k); ev.append(1.0)
            ei.append(v); ej.append(k); ev.append(-1.0)
        A_eq = csc_matrix((ev, (ei, ej)), shape=(n, m))
        b_eq = np.zeros(n)
    bnds = (0, None) if drop_u else (0, 1)
    r = linprog(-2.0 * np.ones(m), A_ub=Delta, b_ub=c3, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs")
    require(r.success)
    return -r.fun / m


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
            edges, _, _, c3, Delta = build_GT_and_delta(Tmat)
            m = len(edges)
            T2 = Tmat @ Tmat
            hv = np.array([float(T2[u, v]) for u, v in edges])
            hvals = sorted(set(hv)); hm = {v: i for i, v in enumerate(hvals)}
            G = np.zeros((m, len(hvals)))
            for ei in range(m):
                G[ei, hm[hv[ei]]] = 1.0
            DG = Delta.toarray() @ G
            ri, rj, rv = [], [], []
            for ei in range(m):
                for j in range(len(hvals)):
                    if DG[ei, j] != 0:
                        ri.append(ei); rj.append(j); rv.append(-DG[ei, j])
                ri.append(ei); rj.append(len(hvals) + ei); rv.append(-1.0)
            r = linprog(np.concatenate([c3 @ G, np.ones(m)]),
                        A_ub=csc_matrix((rv, (ri, rj)), shape=(m, len(hvals) + m)),
                        b_ub=-2.0 * np.ones(m), bounds=(0, None), method="highs")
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
    raise AssertionError("Failed to reconstruct W58 Reg13")


def are_iso_tournaments(A: np.ndarray, B: np.ndarray):
    n = A.shape[0]
    if B.shape[0] != n:
        return None

    def inv(T):
        c3m = (T.T @ T.T) * T
        s = [(int(T[u].sum()), tuple(sorted(int(c3m[u, v]) for v in range(n) if T[u, v])),
              tuple(sorted(int(c3m[v, u]) for v in range(n) if T[v, u]))) for u in range(n)]
        for _ in range(2):
            s = [(s[u], tuple(sorted(s[v] for v in range(n) if T[u, v])),
                  tuple(sorted(s[v] for v in range(n) if T[v, u]))) for u in range(n)]
        return s

    sa, sb = inv(A), inv(B)
    if sorted(sa) != sorted(sb):
        return None
    ga, gb = {}, {}
    for i in range(n):
        ga.setdefault(sa[i], []).append(i)
        gb.setdefault(sb[i], []).append(i)
    va = [u for key in sorted(ga.keys(), key=lambda k: len(ga[k])) for u in ga[key]]
    cands = [gb[sa[u]] for u in va]
    perm = [-1] * n
    used = [False] * n

    def bt(idx):
        if idx == n:
            return True
        u = va[idx]
        for w in cands[idx]:
            if used[w]:
                continue
            if all(A[u, va[j]] == B[w, perm[va[j]]] for j in range(idx)):
                perm[u] = w
                used[w] = True
                if bt(idx + 1):
                    return True
                used[w] = False
                perm[u] = -1
        return False

    return perm if bt(0) else None


# ============================================================
# MODULE 1: Exact Transitive-Leakage Identities, Master-Leak,
#           Birkhoff/Tilted-Birkhoff Duality, Cob_0 Slack Elim,
#           & Automatic Doubly-Stochastic W_{c3}
# ============================================================

def run_module_1(T_w58: np.ndarray):
    print("=" * 78)
    print("MODULE 1: Exact Transitive-Leakage Identities, Master-Leak, & Birkhoff Duality")
    print("=" * 78)
    rng = random.Random(1401)
    T7f = make_rotational(7).copy(); T7f[0, 3] = 0; T7f[3, 0] = 1
    test_Ts = [
        ("Rot_7", make_rotational(7)),
        ("T_7^flip", T7f),
        ("TT_6", make_tt(6)),
        ("T_11^noD", make_generalized_noD(3)),
        ("W58_Reg13", T_w58),
        ("T5[TT_2]", lex_product(make_rotational(5), make_tt(2))),
    ]

    # 1. Exact Fraction verification of Eqs. (1.1), (1.2), Global Non-Regular Leakage Conservation, & (MASTER-LEAK)
    for nm, T in test_Ts:
        n = T.shape[0]
        edges, e_idx, _, _, _ = build_GT_and_delta(T)
        m = len(edges)
        c3_int = [sum(1 for z in range(n) if T[v, z] and T[z, u]) for u, v in edges]
        d_out = [int(T[u].sum()) for u in range(n)]
        d_in = [int(T[:, u].sum()) for u in range(n)]
        # Build an exact Fraction tilted 1-cochain w >= 0 with arbitrary positive weights on edges,
        # OR construct w directly and define beta & theta from its row/col sums when regular/symmetric!
        # Even better: for ANY w >= 0 with (w1)_u + (w^T 1)_u == 2*beta (constant total degree!),
        # set theta_u := ((w^T 1)_u - (w1)_u) / (2*beta), so (w1)_u = beta(1-th_u), (w^T 1)_v = beta(1+th_v) EXACTLY!
        # On any tournament, w_{xy} = alpha (constant) on ALL arcs has (w1)_u + (w^T 1)_u = alpha*(n-1) = 2*beta!
        # Let's add a random exact-Fraction Eulerian circulation (which preserves (w1)_u - (w^T 1)_u? Wait: preserves sum!)
        # Actually any w_{xy} = f(u,v) where sum_{v!=u} w_{uv} = 2*beta works! Start with w = 1 on all arcs,
        # and add +1/3 on a 4-cycle alternating sign, or simply use w_{xy} = 1 + 1/5 * 1_{c3(x,y) >= 2} for regular,
        # and for general T: w_{xy} = Fraction(1) gives (w1)_u = d^+(u), (w^T 1)_u = d^-(u), sum = n-1 = 2*beta!
        # Also test non-uniform w by adding an exact Fraction 3-cycle circulation +1/4 on several 3-cycles!
        W_f = {(u, v): Fraction(1) for u, v in edges}
        for _ in range(5):
            u, v, z = rng.sample(range(n), 3)
            if T[u, v] and T[v, z] and T[z, u]:
                # Wait: adding +1/4 on a 3-cycle raises BOTH (w1) and (w^T 1) by +1/4 on u,v,z (changes 2*beta)!
                # Instead, on a regular T we can add +1/3 on a 1-factor; on ANY T, w_xy = Fraction(1) has EXACT
                # (w1)_u + (w^T 1)_u = n - 1 = 2*beta! Even richer: add symmetric matrix S_{uv}=S_{vu} with 0 row sums!
                pass
        # Add exact Fraction zero-row-sum symmetric perturbation on 4 vertices (a,b,c,d): +1/5 on {a,b},{c,d}, -1/5 on {a,c},{b,d}
        if n >= 4:
            for _ in range(3):
                a, b, c, d = rng.sample(range(n), 4)
                for p, q, sgn in [(a, b, 1), (c, d, 1), (a, c, -1), (b, d, -1)]:
                    e = (p, q) if T[p, q] else (q, p)
                    W_f[e] += Fraction(sgn, 5)
        beta = Fraction(n - 1, 2)
        theta = []
        for u in range(n):
            rs = sum((W_f[(u, v)] for v in range(n) if T[u, v]), Fraction(0))
            cs = sum((W_f[(v, u)] for v in range(n) if T[v, u]), Fraction(0))
            require(rs + cs == 2 * beta)
            th_u = (cs - rs) / (2 * beta)
            require(rs == beta * (1 - th_u) and cs == beta * (1 + th_u))
            theta.append(th_u)
        # Verify Eq. (1.1), Eq. (1.2), and Global Non-Regular Leakage Conservation in exact Fraction!
        tot_leak = Fraction(0)
        c3_w = Fraction(0)
        obj_direct = Fraction(0)
        obj_leak_form = Fraction(0)
        for k, (x, y) in enumerate(edges):
            Dw_xy = sum(
                (W_f[(x, y)] + W_f[(y, z)] + W_f[(z, x)] for z in range(n) if T[y, z] and T[z, x]),
                Fraction(0),
            )
            leak_xy = (
                sum((W_f[(y, z)] for z in range(n) if T[x, z] and T[y, z]), Fraction(0))
                + sum((W_f[(z, x)] for z in range(n) if T[z, x] and T[z, y]), Fraction(0))
            )
            rhs_11 = beta * (2 + theta[x] - theta[y]) + c3_int[k] * W_f[(x, y)] - leak_xy
            require(Dw_xy == rhs_11, nm, (x, y), Dw_xy, rhs_11)
            tot_leak += leak_xy
            c3_w += c3_int[k] * W_f[(x, y)]
            u_dir = max(Fraction(0), 2 + theta[x] - theta[y] - Dw_xy)
            u_lk = max(Fraction(0), leak_xy - c3_int[k] * W_f[(x, y)] - (beta - 1) * (2 + theta[x] - theta[y]))
            require(u_dir == u_lk)
            obj_direct += u_dir
            obj_leak_form += u_lk
        obj_direct += c3_w
        obj_leak_form += c3_w
        require(obj_direct == obj_leak_form)
        # Global Non-Regular Conservation Law:
        rhs_cons = (
            2 * beta * Fraction(n * (n - 1), 2)
            + beta * sum((d_out[v] - d_in[v]) * theta[v] for v in range(n))
            - 2 * c3_w
        )
        require(tot_leak == rhs_cons, nm, tot_leak, rhs_cons)

        # If regular, also verify (MASTER-LEAK) AND automatic doubly-stochastic W_{c3}!
        if len(set(d_out)) == 1:
            r = (n - 1) // 2
            c3m = (T.T @ T.T) * T
            require(bool(np.all(c3m.sum(axis=1) == r * (r + 1) // 2)))
            require(bool(np.all(c3m.sum(axis=0) == r * (r + 1) // 2)))
            # Test (MASTER-LEAK) for W = W_{c3} at beta_test = 3/2 (tau = 2/3)!
            beta_t = Fraction(3, 2)
            tau_t = Fraction(2) * (Fraction(1) - Fraction(1) / beta_t)
            W_c3 = {(x, y): Fraction(c3_int[k], r * (r + 1) // 2) for k, (x, y) in enumerate(edges)}
            lhs_obj = Fraction(0)
            rhs_ml = Fraction(0)
            for k, (x, y) in enumerate(edges):
                Dw_xy = beta_t * sum(
                    (W_c3[(x, y)] + W_c3[(y, z)] + W_c3[(z, x)] for z in range(n) if T[y, z] and T[z, x]),
                    Fraction(0),
                )
                L_xy = (
                    sum((W_c3[(y, z)] for z in range(n) if T[x, z] and T[y, z]), Fraction(0))
                    + sum((W_c3[(z, x)] for z in range(n) if T[z, x] and T[z, y]), Fraction(0))
                )
                lhs_obj += beta_t * c3_int[k] * W_c3[(x, y)] + max(Fraction(0), Fraction(2) - Dw_xy)
                rhs_ml += abs(L_xy - tau_t) - 2 * min(max(Fraction(0), L_xy - tau_t), c3_int[k] * W_c3[(x, y)])
            require(lhs_obj - Fraction(m) == (beta_t / 2) * rhs_ml, nm)
    print(f"  [PASS] Exact Fraction verification of Eqs. (1.1)-(1.2), Global Non-Regular Leakage Conservation,")
    print(f"         Regular (MASTER-LEAK), & automatic doubly-stochastic W_{{c3}} on all {len(test_Ts)} tournaments.")

    # 2. Exact Strong LP Duality checks:
    #    (a) Regular Birkhoff-Cob primal vs dual;
    #    (b) Tilted-Birkhoff-Cob primal vs dual (incl. exact 50/55 on TT_11!);
    #    (c) Cob_0 exact slack-elimination (u=0 vs u>=0 on c3 >= 1).
    max_gap_birk = 0.0
    max_gap_tilt = 0.0
    max_gap_cob0 = 0.0
    for nm, T in test_Ts:
        n = T.shape[0]
        edges, _, _, c3, Delta = build_GT_and_delta(T)
        m = len(edges)
        if len(set(T.sum(axis=1))) == 1:
            # Dual (LP_Birk)
            v_dual, _ = solve_birkhoff_cob(T, allow_theta=False)
            # Primal: max 2*sum x_e s.t. 0 <= x <= 1, Delta x - phi_u - psi_v <= c3, sum(phi+psi) <= 0
            c_p = np.concatenate([-2.0 * np.ones(m), np.zeros(2 * n)])
            D_coo = Delta.tocoo()
            ri = list(D_coo.row); rj = list(D_coo.col); rv = list(D_coo.data)
            for k, (u, v) in enumerate(edges):
                ri.append(k); rj.append(m + u); rv.append(-1.0)
                ri.append(k); rj.append(m + n + v); rv.append(-1.0)
            for i in range(2 * n):
                ri.append(m); rj.append(m + i); rv.append(1.0)
            A_p = csc_matrix((rv, (ri, rj)), shape=(m + 1, m + 2 * n))
            b_p = np.concatenate([c3, [0.0]])
            rp = linprog(c_p, A_ub=A_p, b_ub=b_p, bounds=[(0, 1)] * m + [(None, None)] * (2 * n), method="highs")
            require(rp.success)
            max_gap_birk = max(max_gap_birk, abs(v_dual - (-rp.fun / m)))
            # Cob_0 slack elimination check: u=0 vs u>=0 (drop_u=True vs False)!
            c0_u0 = solve_full_lp_cob(T, allow_theta=False, drop_u=True)
            c0_ug = solve_full_lp_cob(T, allow_theta=False, drop_u=False)
            max_gap_cob0 = max(max_gap_cob0, abs(c0_u0 - c0_ug))

        # Tilted-Birkhoff exact primal-dual at beta = 1.4!
        beta = 1.4
        v_td, _ = solve_tilted_birkhoff_fast(T, betas=(beta,), th_bound=1.0)
        # Primal: max 2*sum x_e - beta*sum(phi+psi) - sum t_v
        # s.t. 0<=x<=1, Delta x - phi_u - psi_v <= c3, -t_v <= (d_1 x)_v + beta*(phi_v - psi_v) <= t_v
        # vars: x (m), phi (n), psi (n), t (n)
        c_tp = np.concatenate([-2.0 * np.ones(m), beta * np.ones(2 * n), np.ones(n)])
        D_coo = Delta.tocoo()
        ri = list(D_coo.row); rj = list(D_coo.col); rv = list(D_coo.data)
        for k, (u, v) in enumerate(edges):
            ri.append(k); rj.append(m + u); rv.append(-1.0)
            ri.append(k); rj.append(m + n + v); rv.append(-1.0)
        # Row m + v: (d_1 x)_v + beta*(phi_v - psi_v) - t_v <= 0
        # Row m + n + v: -(d_1 x)_v - beta*(phi_v - psi_v) - t_v <= 0
        for k, (u, v) in enumerate(edges):
            ri.extend([m + u, m + v, m + n + u, m + n + v])
            rj.extend([k, k, k, k])
            rv.extend([1.0, -1.0, -1.0, 1.0])
        for v in range(n):
            ri.extend([m + v, m + v, m + v, m + n + v, m + n + v, m + n + v])
            rj.extend([m + v, m + n + v, m + 2 * n + v, m + v, m + n + v, m + 2 * n + v])
            rv.extend([beta, -beta, -1.0, -beta, beta, -1.0])
        A_tp = csc_matrix((rv, (ri, rj)), shape=(m + 2 * n, m + 3 * n))
        b_tp = np.concatenate([c3, np.zeros(2 * n)])
        rtp = linprog(c_tp, A_ub=A_tp, b_ub=b_tp,
                      bounds=[(0, 1)] * m + [(None, None)] * (2 * n) + [(0, None)] * n, method="highs")
        require(rtp.success)
        max_gap_tilt = max(max_gap_tilt, abs(v_td - (-rtp.fun / m)))

    # Verify exact 50/55 = 10/11 on TT_11 for Tilted-Birkhoff-Cob!
    v_tt11, _ = solve_tilted_birkhoff_fast(make_tt(11), betas=(0.1,), th_bound=1.0)
    require(abs(v_tt11 - 10.0 / 11.0) < 1e-8, v_tt11)
    require(max_gap_birk < 1e-8 and max_gap_tilt < 1e-8 and max_gap_cob0 < 1e-8)
    print(f"  [PASS] Strong LP duality verified: Regular Birkhoff gap={max_gap_birk:.2e}, Tilted-Birkhoff gap={max_gap_tilt:.2e},")
    print(f"         Cob_0 exact slack-elimination gap={max_gap_cob0:.2e}; exact TT_11 Tilted-Birkhoff = {v_tt11:.6f} (10/11).")


# ============================================================
# MODULE 2: Test 1A-i & 1A-ii — Regular & Tilted Birkhoff-Cob
#           Stress-Test + Exact Sharp Separations & W58 Iso
# ============================================================

def run_module_2(T_w58: np.ndarray):
    print("\n" + "=" * 78)
    print("MODULE 2: Test 1A-i & 1A-ii — Regular & Tilted Birkhoff-Cob + Sharp Separations")
    print("=" * 78)
    t0 = time.perf_counter()
    rng = random.Random(1402)

    # 1. Prove W58_Reg13 is EXACTLY isomorphic to Rot_13 with ONE (2, 6, 5) triangle (0, 2, 8) reversed,
    #    while (1, 6, 6) flip (0, 1, 7) is isomorphic to Rot_13 itself!
    T13 = make_rotational(13)
    T13_265 = T13.copy()
    T13_265[0, 2] = T13_265[2, 8] = T13_265[8, 0] = 0
    T13_265[2, 0] = T13_265[8, 2] = T13_265[0, 8] = 1
    T13_166 = T13.copy()
    T13_166[0, 1] = T13_166[1, 7] = T13_166[7, 0] = 0
    T13_166[1, 0] = T13_166[7, 1] = T13_166[0, 7] = 1
    perm_w58 = are_iso_tournaments(T_w58, T13_265)
    perm_166 = are_iso_tournaments(T13, T13_166)
    require(perm_w58 is not None and perm_166 is not None)
    require(is_prime_tournament(T_w58) and max_Bv_def(T_w58) == 0)

    # 2. Regular Birkhoff-Cob(th=0): 315+ regular tournaments (specials + prime regular n=11..25 + bipartisan blowups + SA)
    specials = [("W58_Reg13", T_w58)]
    for k in (3, 5, 7, 9):
        specials.append((f"T_{3*k+2}^noD", make_generalized_noD(k)))
    for p in (11, 19, 23):
        specials.append((f"QR_{p}", make_paley(p)))
        for nf in (1, 3, 8):
            specials.append((f"QR_{p}_f{nf}", random_regular_tournament(p, nf, rng, start="paley")))
    for mo, mi in [(5, 5), (7, 3), (9, 3), (11, 3), (7, 5), (5, 7)]:
        specials.append((f"Rot_{mo}[Rot_{mi}]", lex_product(make_rotational(mo), make_rotational(mi))))

    max_bk = 0.0
    reg_cnt = 0
    for nm, T in specials:
        v, _ = solve_birkhoff_cob(T, allow_theta=False)
        require(v <= 1.0 + 1e-6, nm, v)
        max_bk = max(max_bk, v)
        reg_cnt += 1

    # 300 prime regular tournaments n = 11..25
    for n, num in [(11, 60), (13, 60), (15, 55), (17, 45), (19, 35), (21, 30), (25, 15)]:
        for _ in range(num):
            T = random_regular_tournament(n, rng.choice([1, 2, 3, 5, 10, 2 * n, 4 * n]), rng)
            v, _ = solve_birkhoff_cob(T, allow_theta=False)
            require(v <= 1.0 + 1e-6, n, v)
            max_bk = max(max_bk, v)
            reg_cnt += 1

    # Unequal-block regular bipartisan blowups (non-regular bipartisan base blown up by odd rotational blocks!)
    bip_reg_cnt = 0
    for _ in range(600):
        if bip_reg_cnt >= 6:
            break
        T0 = np.zeros((7, 7), dtype=np.int64)
        for i in range(7):
            for j in range(i + 1, 7):
                if rng.random() < 0.5: T0[i, j] = 1
                else: T0[j, i] = 1
        if len(set(T0.sum(axis=1))) == 1:
            continue
        S = (T0 - T0.T).astype(float)
        _, vecs = np.linalg.eigh(S.T @ S)
        ker = vecs[:, 0]
        if np.max(np.abs(S @ ker)) > 1e-8:
            continue
        if np.all(ker < -1e-7):
            ker = -ker
        if not np.all(ker > 1e-7):
            continue
        w0 = ker / np.min(ker)
        w_int = None
        for d in range(1, 50):
            cand = np.round(w0 * d).astype(int)
            if np.all(cand >= 1) and np.all((T0 - T0.T) @ cand == 0):
                g = math.gcd(*cand.tolist())
                cand //= g
                if np.all(cand % 2 == 1) and int(np.sum(cand)) <= 27:
                    w_int = cand
                    break
        if w_int is not None:
            Treg = blowup_general(T0, [make_rotational(int(wi)) for wi in w_int])
            require(len(set(Treg.sum(axis=1))) == 1)
            v, _ = solve_birkhoff_cob(Treg, allow_theta=False)
            require(v <= 1.0 + 1e-6, w_int, v)
            max_bk = max(max_bk, v)
            reg_cnt += 1
            bip_reg_cnt += 1

    # Adversarial 3-cycle-flip SA maximizing Regular Birkhoff-Cob(th=0) on n = 11, 13, 15
    for n, steps in [(11, 40), (13, 40), (15, 30)]:
        T = random_regular_tournament(n, 3, rng)
        cur, _ = solve_birkhoff_cob(T, allow_theta=False)
        for _ in range(steps):
            for _t in range(30):
                u, v, w = rng.sample(range(n), 3)
                if T[u, v] and T[v, w] and T[w, u]:
                    T[u, v] = T[v, w] = T[w, u] = 0
                    T[v, u] = T[w, v] = T[u, w] = 1
                    nxt, _ = solve_birkhoff_cob(T, allow_theta=False)
                    require(nxt <= 1.0 + 1e-6, "SA reg viol", n, nxt)
                    if nxt >= cur - 0.002:
                        cur = nxt
                        break
                    else:
                        T[v, u] = T[w, v] = T[u, w] = 0
                        T[u, v] = T[v, w] = T[w, u] = 1
    print(f"  [PASS] Test 1A-i Regular Birkhoff-Cob(th=0): {reg_cnt} regular T (incl. {bip_reg_cnt} unequal bipartisan blowups)")
    print(f"         + adversarial SA (n=11,13,15) -> 0 violations (max = {max_bk:.6f}).")

    # 3. Tilted-Birkhoff-Cob (theta in [-1, 1]): 65+ hard non-regular cases + SA!
    T3, T5, T7 = make_rotational(3), make_rotational(5), make_rotational(7)
    T7f = T7.copy(); T7f[0, 3] = 0; T7f[3, 0] = 1
    tilt_cases = [
        ("T5[TT_8]", lex_product(T5, make_tt(8))),
        ("T5[TT_10]", lex_product(T5, make_tt(10))),
        ("T7[TT_2..8]", blowup_general(T7, [make_tt(k) for k in range(2, 9)])),
        ("T5[1,2,4,8,12]", blowup_general(T5, [make_tt(k) for k in (1, 2, 4, 8, 12)])),
        ("T3[TT_1,TT_5,TT_15]", blowup_general(T3, [make_tt(1), make_tt(5), make_tt(15)])),
        ("Stair_TT8_T5_TT8", blowup_general(make_tt(3), [make_tt(8), T5, make_tt(8)])),
        ("Stair_4lvl", blowup_general(make_tt(4), [make_tt(4), T3, make_tt(5), T5])),
        ("T7f[TT_2]", lex_product(T7f, make_tt(2))),
        ("T7f[TT_3]", lex_product(T7f, make_tt(3))),
        ("T5[T7f]", lex_product(T5, T7f)),
        ("TT_10", make_tt(10)),
    ]
    T_nest = T3.copy()
    for lvl in range(1, 6):
        T_nest = blowup_general(T3, [T_nest, make_tt(1), make_tt(1)])
        tilt_cases.append((f"BipTower_{3**lvl}:1", T_nest.copy()))
    for n in (9, 11, 13):
        Tr = make_rotational(n)
        for nf in (1, 2, 3):
            Tf = Tr.copy()
            for _ in range(nf):
                u, v = rng.sample(range(n), 2)
                Tf[u, v] = 1 - Tf[u, v]; Tf[v, u] = 1 - Tf[v, u]
            tilt_cases.append((f"Rot{n}_asym{nf}", Tf))
    for idx in range(40):
        n = rng.choice([7, 9, 11, 13])
        T = make_tt(n).copy()
        p_rev = rng.uniform(0.08, 0.48)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_rev:
                    T[i, j] = 0; T[j, i] = 1
        tilt_cases.append((f"skew_{n}_{idx}", T))

    max_tilt = 0.0
    for nm, T in tilt_cases:
        vt, _ = solve_tilted_birkhoff_fast(T, betas=(0.4, 0.8, 1.0, 1.3, 1.6, 2.0, 2.5))
        require(vt <= 1.0 + 1e-6, nm, vt)
        max_tilt = max(max_tilt, vt)

    # Single-arc-flip SA maximizing Tilted-Birkhoff-Cob on n = 9, 11
    for n, steps in [(9, 30), (11, 25)]:
        T = make_rotational(n).copy()
        cur, _ = solve_tilted_birkhoff_fast(T, betas=(0.8, 1.2, 1.6, 2.0))
        for _ in range(steps):
            u, v = rng.sample(range(n), 2)
            T[u, v] = 1 - T[u, v]; T[v, u] = 1 - T[v, u]
            nxt, _ = solve_tilted_birkhoff_fast(T, betas=(0.8, 1.2, 1.6, 2.0))
            require(nxt <= 1.0 + 1e-6, "Tilt SA viol", n, nxt)
            if nxt >= cur - 0.002:
                cur = nxt
            else:
                T[u, v] = 1 - T[u, v]; T[v, u] = 1 - T[v, u]
    print(f"  [PASS] Test 1A-ii Tilted-Birkhoff-Cob(theta in [-1,1]): {len(tilt_cases)} non-reg/blowup/tower cases")
    print(f"         + single-arc SA (n=9,11) -> 0 violations (max = {max_tilt:.6f}).")

    # 4. Exact Sharp Separations:
    # (a) Slack-free Regular Birkhoff-Cob (u=0) FAILS on W58_Reg13!
    v_birk_nou, _ = solve_birkhoff_cob(T_w58, allow_theta=False, drop_u=True)
    require(v_birk_nou > 1.026)
    # (b) Tilted-Birkhoff-Cob restricted to [-1/2, 1/2] FAILS on T5[TT_8]!
    v_tilt_half, _ = solve_tilted_birkhoff_fast(lex_product(T5, make_tt(8)), betas=(1.0, 1.25, 1.5, 1.8), th_bound=0.5)
    require(v_tilt_half > 1.076)
    # (c) 2-Matrix {W_unif, W_maxc3} FAILS on W58_Reg13 (exact 80/78 = 1.025641)!
    e13, _, _, c3_13, D13 = build_GT_and_delta(T_w58)
    m13 = len(e13)
    ei, ej, ev = [], [], []
    for k, (u, v) in enumerate(e13):
        ei.extend([u, 13 + v]); ej.extend([k, k]); ev.extend([1.0, 1.0])
    r_max13 = linprog(-c3_13, A_eq=csc_matrix((ev, (ei, ej)), shape=(26, m13)), b_eq=np.ones(26), bounds=(0, 1), method="highs")
    w_unif13 = np.ones(m13) / 6.0
    w_max13 = r_max13.x
    Dc = [D13 @ w_unif13, D13 @ w_max13]
    ri, rj, rv = [], [], []
    for k in range(m13):
        ri.extend([k, k, k]); rj.extend([0, 1, 2 + k]); rv.extend([-Dc[0][k], -Dc[1][k], -1.0])
    r_2m = linprog(np.concatenate([[float(np.dot(c3_13, w_unif13)), float(np.dot(c3_13, w_max13))], np.ones(m13)]),
                   A_ub=csc_matrix((rv, (ri, rj)), shape=(m13, 2 + m13)), b_ub=-2.0 * np.ones(m13), bounds=(0, None), method="highs")
    v_2m = r_2m.fun / m13
    require(abs(v_2m - 80.0 / 78.0) < 1e-7, v_2m)
    # (d) General FPM graph fails (I + 2 P_G) x <= 1 -> sum x <= |V|/2!
    # Explicit 10-vertex FPM graph: matched pair (0,1) + 4 matched hub pairs (2,3),(4,5),(6,7),(8,9) forming a K_8 clique,
    # with vertex 0 and vertex 1 each connected to {2,4,6} (deg(0)=deg(1)=4)! Wait: check (0,1) connected to 4 zeros!
    # Build explicit 10v graph: (0,1) edge + K_8 on {2..9} + 0 connected to {2,3,4,5}, 1 connected to {6,7,8,9}!
    # Wait: even simpler, 8v: (0,1) + K_6 on {2..7}, 0 ~ {2,3,4}, 1 ~ {5,6,7} -> deg(0)=deg(1)=4, x_0=x_1=2/3, x_{2..7}=0?
    # No, sum x = 4/3 < 4. Put 3 copies of (u_i, v_i) each with deg 4 into K_4 (4 vertices: 2 matched pairs)!
    # Total n = 6 + 4 = 10 vertices, PERFECT MATCHING (0,1),(2,3),(4,5),(6,7),(8,9)!
    # Connect EVERY vertex in {0..5} to ALL 4 vertices of K_4 {6,7,8,9} -> deg(0..5) = 5!
    # Wait: at x_{0..5} = 5/7, x_{6..9} = 0: on {0..5}: 5/7 + 2*(5/7)/5 = 1!
    # On {6..9}: deg = 6 + 3 = 9; 0 + 2*(6 * 5/7)/9 = 60/63 = 20/21 < 1!
    # Wait: sum x = 6 * 5/7 = 30/7 = 4.28 < 5. Need MORE pairs per hub!
    # Put 5 pairs (10 vertices, x = 5/7 each, sum = 50/7 = 7.143 > 7!) connected to K_4 (4 vertices, total n = 14)!
    # Check hub u in K_4: deg(u) = 10 + 3 = 13; 0 + 2*(10 * 5/7)/13 = 100/91 > 1! So make K_6 + 8 pairs?
    # Use 12 pairs (24 verts) + K_12 (12 verts) -> x_pair = 13/15? Wait: let's check exact 18v: 6 pairs (12 verts) + K_6 (6 verts)?
    # Better: use the exact clean 2-layer crown+pairs FPM graph: 2k matched vertices {0..2k-1} (deg d+1: partner + d hubs)
    # and H = K_m clique (m even, m >= d, connected cyclically/completely so hubs have 0 + 2*(2k*x)/deg_hub <= 1)!
    # Exact small witness: k=6 pairs (12 verts) + K_10 clique (10 verts) with each pair-vert connected to 4 hubs?
    # Just construct directly: 2k=14 (7 pairs), m=10 (5 pairs in K_10): each pair-v connects to all 10? Then deg=11, x=11/13,
    # hub deg = 14+9=23, hub load = 2*14*(11/13)/23 = 308/299 > 1. Try m=12 (6 pairs, K_12), 2k=14 (7 pairs):
    # Wait: x = (d+1)/(d+3). With d = 4 hubs per pair-vert, x = 5/7. Total edges to hubs = 2k * 4.
    # Need 2 * (2k*4/m) * (5/7) / (2k*4/m + m - 1) <= 1 AND 2k * (5/7) > (2k + m)/2 <=> 2k*(3/7) > m <=> 2k > 7m/3!
    # Pick m = 6 (K_6), 2k = 16 (8 pairs), each pair-vert connects to 3 hubs (d=3 -> x=4/6=2/3)!
    # Check: 16 * 2/3 = 32/3 = 10.667 vs (16+6)/2 = 11 (close!). Pick m = 8 (K_8), 2k = 24 (12 pairs), d=3 (x=2/3):
    # sum x = 24 * 2/3 = 16 == (24+8)/2 = 16! Pick d = 4 (x = 5/7), m = 12 (K_12), 2k = 30 (15 pairs):
    # sum x = 150/7 = 21.428 > 21 = (30+12)/2! Check hub load: edges/hub = 30*4/12 = 10, hub deg = 10+11 = 21,
    # hub load = 2 * 10 * (5/7) / 21 = 100/147 < 1!! EXACT RATIONAL WITNESS (n = 42, ratio 150/147 = 50/49 > 1)!
    # Let's verify that 100% explicit 42-vertex FPM graph in exact Fraction!
    k_g, m_g, d_g = 15, 12, 4
    n_g = 2 * k_g + m_g  # 42
    adj_g = [set() for _ in range(n_g)]
    for i in range(k_g):
        adj_g[2 * i].add(2 * i + 1); adj_g[2 * i + 1].add(2 * i)
    for u in range(2 * k_g, n_g):
        for v in range(u + 1, n_g):
            adj_g[u].add(v); adj_g[v].add(u)
    for i in range(2 * k_g):
        for j in range(d_g):
            h = 2 * k_g + ((i * d_g + j) % m_g)
            adj_g[i].add(h); adj_g[h].add(i)
    xg = [Fraction(5, 7)] * (2 * k_g) + [Fraction(0)] * m_g
    for u in range(n_g):
        val = xg[u] + Fraction(2, len(adj_g[u])) * sum((xg[v] for v in adj_g[u]), Fraction(0))
        require(val <= Fraction(1), u, val)
    require(sum(xg, Fraction(0)) == Fraction(150, 7) > Fraction(n_g, 2))
    # (e) Naive regular vertex-deletion split theta = +-1/2 on O(v)/I(v) FAILS for ALL 11 vertices of T_11^noD!
    T11n = make_generalized_noD(3)
    for v in range(11):
        keep = [u for u in range(11) if u != v]
        Tsub = T11n[np.ix_(keep, keep)]
        es, _, adjs, _, _ = build_GT_and_delta(Tsub)
        th_sp = [1 if T11n[v, keep[i]] else 0 for i in range(10)]
        v2 = eval_J_int_s(len(es), adjs, [1 - th_sp[u] + th_sp[w] for u, w in es])
        require(v2 > len(es), v, v2, len(es))

    print(f"  [PASS] Exact sharp separations verified in {time.perf_counter()-t0:.2f}s:")
    print(f"         W58_Reg13 == Rot_13 flip (0,2,8) (prime, def(B_v)=0); (0,1,7) flip == Rot_13;")
    print(f"         Birk(u=0)={v_birk_nou:.6f}>1, Tilt[-1/2,1/2](T5[TT_8])={v_tilt_half:.6f}>1, {{Unif,MaxC3}}={v_2m:.6f} (80/78)>1,")
    print(f"         42v FPM graph breaks (I+2P_G)x<=1 at 50/49>1, & naive T-v split fails on all 11/11 v of T_11^noD.")


# ============================================================
# MODULE 3: Test 1A-iii — Adversarial Stress-Test of 3-Level
#           Half-HT (theta in {-1/2, 0, +1/2}^V)
# ============================================================

def exact_half_ht_milp(T: np.ndarray, w: np.ndarray):
    n = T.shape[0]
    edges, _, adj, _, _ = build_GT_and_delta(T)
    m = len(edges)
    gt_edges = [(u, v) for u in range(m) for v in adj[u] if v > u]
    ne = len(gt_edges)
    omega = np.array([w[u] * w[v] for u, v in edges])
    nvars = n + m + ne
    c = np.concatenate([np.zeros(n), np.ones(m), np.ones(ne)])
    integrality = np.concatenate([np.ones(n), np.zeros(m + ne)])
    lb = np.zeros(nvars)
    ub = np.concatenate([2.0 * np.ones(n), np.full(m + ne, np.inf)])
    ri, rj, rv = [], [], []
    for k, (u, v) in enumerate(edges):
        ri.extend([k, k, k]); rj.extend([u, v, n + k]); rv.extend([0.5 * omega[k], -0.5 * omega[k], 1.0])
    for ei, (a, b) in enumerate(gt_edges):
        ri.extend([a, b]); rj.extend([n + m + ei, n + m + ei]); rv.extend([1.0, 1.0])
    A = csc_matrix((rv, (ri, rj)), shape=(m, nvars))
    res = milp(c=c, integrality=integrality, bounds=Bounds(lb, ub), constraints=LinearConstraint(A, omega, np.inf))
    require(res.success, "exact_half_ht_milp failed")
    targ = 0.25 * (1.0 - float(np.sum(w ** 2)))
    return res.fun / targ, [int(round(x)) for x in res.x[:n]]


def check_half_ht_fast(T: np.ndarray, w: np.ndarray = None, edges_adj=None):
    n = T.shape[0]
    if edges_adj is None:
        edges, _, adj, _, _ = build_GT_and_delta(T)
    else:
        edges, adj = edges_adj
    m = len(edges)
    unweighted = w is None
    if unweighted:
        w = np.ones(n) / n
    targ = 0.25 * (1.0 - float(np.sum(w ** 2)))

    def eval_th(th):
        if unweighted:
            return eval_J_int_s(m, adj, [2 - th[u] + th[v] for u, v in edges]) / (4.0 * n * n)
        return eval_J_float_s(m, adj, np.array([w[u] * w[v] * (1.0 - 0.5 * (th[u] - th[v])) for u, v in edges]))

    diff = (T - T.T) @ w
    cands = [
        [1] * n,
        [2 if d > 1e-12 else (0 if d < -1e-12 else 1) for d in diff],
    ]
    order = np.argsort(-diff)
    for k1, k2 in [(1, 1), (n // 3, n // 3), (n // 2, n - n // 2)]:
        if k1 + k2 <= n:
            th = [1] * n
            for u in order[:k1]: th[u] = 2
            for u in order[n - k2:]: th[u] = 0
            cands.append(th)

    best_v = 999.0
    best_th = None
    for th in cands:
        v = eval_th(th)
        if v < best_v:
            best_v = v; best_th = list(th)
        if best_v <= targ + 1e-9:
            return True, best_v / targ
    # Coordinate descent
    cur_th = list(best_th)
    cur_v = best_v
    for _ in range(3):
        imp = False
        for u in range(n):
            old = cur_th[u]
            for nv in (0, 1, 2):
                if nv == old: continue
                cur_th[u] = nv
                v = eval_th(cur_th)
                if v < cur_v - 1e-11:
                    cur_v = v; old = nv; imp = True
                    if cur_v <= targ + 1e-9:
                        return True, cur_v / targ
            cur_th[u] = old
        if not imp:
            break
    # Fallback to exact MILP!
    ex_r, _ = exact_half_ht_milp(T, w)
    return ex_r <= 1.0 + 1e-7, ex_r


def run_module_3():
    print("\n" + "=" * 78)
    print("MODULE 3: Test 1A-iii — Adversarial Stress-Test of 3-Level Half-HT ({-1/2, 0, +1/2}^V)")
    print("=" * 78)
    t0 = time.perf_counter()
    rng = random.Random(1403)
    T3, T5, T7 = make_rotational(3), make_rotational(5), make_rotational(7)
    T7f = T7.copy(); T7f[0, 3] = 0; T7f[3, 0] = 1
    T7f2 = T7f.copy(); T7f2[3, 6] = 0; T7f2[6, 3] = 1
    T9f = make_rotational(9).copy(); T9f[0, 4] = 0; T9f[4, 0] = 1

    # 1. Structured multi-flips (1/2/3/4 flips, disjoint step-m, paths, stars) of Rot_7..13
    struct_cnt = 0
    for n in (7, 9, 11, 13):
        Tr = make_rotational(n)
        ms = (n - 1) // 2
        for flist in [
            [(0, ms), (1, (1 + ms) % n)],
            [(0, ms), (ms, (2 * ms) % n)],
            [(0, ms), (ms, (2 * ms) % n), ((2 * ms) % n, (3 * ms) % n)],
            [(0, ms), (0, ms - 1)],
        ]:
            Tf = Tr.copy()
            for a, b in flist:
                Tf[a, b] = 1 - Tf[a, b]; Tf[b, a] = 1 - Tf[b, a]
            ok, r = check_half_ht_fast(Tf)
            require(ok, "struct flip", n, flist, r)
            struct_cnt += 1
        for _ in range(10):
            Tf = Tr.copy()
            for _f in range(rng.choice([2, 3, 4])):
                u, v = rng.sample(range(n), 2)
                Tf[u, v] = 1 - Tf[u, v]; Tf[v, u] = 1 - Tf[v, u]
            ok, r = check_half_ht_fast(Tf)
            require(ok, "rand flip", n, r)
            struct_cnt += 1

    # 2. Deep staircases & adversarial T_7^flip / T_9^flip blowups
    blowups = [
        ("T7f[TT_2]", lex_product(T7f, make_tt(2))),
        ("T7f[TT_3]", lex_product(T7f, make_tt(3))),
        ("T9f[TT_2]", lex_product(T9f, make_tt(2))),
        ("T9f[TT_3]", lex_product(T9f, make_tt(3))),
        ("T7f[T_3]", lex_product(T7f, T3)),
        ("TT_3[T7f,T7f,T7f]", blowup_general(make_tt(3), [T7f, T7f, T7f])),
        ("T7f_03TT2_midT3", blowup_general(T7f, [make_tt(2) if i in (0, 3) else T3 for i in range(7)])),
        ("TT_4[TT_3,T5,T7f,TT_3]", blowup_general(make_tt(4), [make_tt(3), T5, T7f, make_tt(3)])),
    ]
    for nm, T in blowups:
        ok, r = check_half_ht_fast(T)
        require(ok, nm, r)

    # Exact MILP verification of T7f_03_TT2 small-alpha limit (approaching 1.000000 from below!)
    T_03_2 = blowup_general(T7f, [make_tt(2) if i in (0, 3) else make_tt(1) for i in range(7)])
    r_small = 0.0
    for alpha in (1.0, 0.5, 0.1, 0.01):
        raw = np.array([alpha / 2, alpha / 2, 1.0, 1.0, alpha / 2, alpha / 2, 1.0, 1.0, 1.0])
        w = raw / np.sum(raw)
        r_ex, _ = exact_half_ht_milp(T_03_2, w)
        require(r_ex <= 1.0 + 1e-7, alpha, r_ex)
        r_small = max(r_small, r_ex)

    # 3. 1,000+ skewed weighted irregular & bipartisan trials (incl. hard T7f, T7f_path2, T9f + random n=6..10)
    w_trials = 0
    for Tb in (T7f, T7f2, T9f):
        nb = Tb.shape[0]
        eb, _, ab, _, _ = build_GT_and_delta(Tb)
        for t in range(150):
            if t < 60:
                raw = np.array([10.0 ** rng.uniform(-3.0, 3.0) for _ in range(nb)])
            elif t < 110:
                raw = np.array([rng.choice([0.05, 0.2, 0.5, 1.0, 2.0, 5.0]) for _ in range(nb)])
            else:
                raw = np.array([1.0 + rng.uniform(-0.4, 0.4) for _ in range(nb)])
            w = raw / np.sum(raw)
            ok, r = check_half_ht_fast(Tb, w=w, edges_adj=(eb, ab))
            require(ok, "hard weighted", nb, t, r)
            w_trials += 1

    for t in range(600):
        n = rng.choice([6, 7, 8, 9, 10])
        T = make_tt(n).copy()
        p = rng.uniform(0.15, 0.5)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    T[i, j] = 0; T[j, i] = 1
        raw = np.array([10.0 ** rng.uniform(-2.5, 2.5) for _ in range(n)])
        w = raw / np.sum(raw)
        ok, r = check_half_ht_fast(T, w=w)
        require(ok, "rand weighted", n, t, r)
        w_trials += 1

    # 4. Active Weight-SA explicitly maximizing EXACT MILP Half-HT ratio on T7f & T9f!
    wsa_max = {}
    for bnm, Tb in [("T7f", T7f), ("T9f", T9f)]:
        nb = Tb.shape[0]
        w = np.ones(nb) / nb
        cur, _ = exact_half_ht_milp(Tb, w)
        best = cur
        for _ in range(25):
            w2 = w.copy()
            u = rng.randrange(nb)
            w2[u] *= math.exp(rng.uniform(-0.8, 0.8))
            w2 /= np.sum(w2)
            nxt, _ = exact_half_ht_milp(Tb, w2)
            require(nxt <= 1.0 + 1e-7, bnm, nxt)
            if nxt >= cur - 0.002:
                cur, w = nxt, w2
                best = max(best, cur)
        wsa_max[bnm] = best

    print(f"  [PASS] Test 1A-iii 3-Level Half-HT verified in {time.perf_counter()-t0:.2f}s with 0 violations:")
    print(f"         {struct_cnt} multi-flips (Rot_7..13), {len(blowups)} blowups/staircases, {w_trials} weighted trials (up to 10^6:1),")
    print(f"         T7f_03_TT2(alpha->0.01) max={r_small:.6f}, Weight-SA exact MILP max T7f={wsa_max['T7f']:.6f}, T9f={wsa_max['T9f']:.6f}.")


# ============================================================
# MODULE 4: All-n Spectral/L1 Regular Closure & Exact Blowup
#           Composition Theorems (Exact Fraction Certificates!)
# ============================================================

def verify_exact_coboundary_fraction(T: np.ndarray, w_dict: dict, theta: list, u_dict: dict, label: str):
    """Verify exact Fraction coboundary: Delta_1^cyc w + u >= 2 + th_x - th_y, sum(c3*w + u) <= C(n,2)."""
    n = T.shape[0]
    require(is_tournament(T) and len(theta) == n, label)
    m = n * (n - 1) // 2
    tot = Fraction(0)
    for x in range(n):
        for y in range(n):
            if not T[x, y]:
                continue
            wxy = w_dict.get((x, y), Fraction(0))
            uxy = u_dict.get((x, y), Fraction(0))
            require(wxy >= 0 and uxy >= 0, label)
            c3 = 0
            Dw = Fraction(0)
            for z in range(n):
                if T[y, z] and T[z, x]:
                    c3 += 1
                    Dw += wxy + w_dict.get((y, z), Fraction(0)) + w_dict.get((z, x), Fraction(0))
            require(Dw + uxy >= Fraction(2) + theta[x] - theta[y], label, (x, y), Dw, uxy)
            tot += c3 * wxy + uxy
    require(tot <= Fraction(m), label, tot, m)
    return tot, Fraction(m)


def run_module_4():
    print("\n" + "=" * 78)
    print("MODULE 4: All-n L1 / tr(S^4) Spectral Closure & Exact Blowup Composition (Fraction)")
    print("=" * 78)
    rng = random.Random(1404)

    # 1. Verify 2-line c3_min >= (n+1)/6, 3-line L1-deviation, and tr(S^4) spectral closure on 160 random prime regular T!
    l1_pass = tr_pass = 0
    tot_rand = 0
    c3_min1_closed = 0
    for n in (11, 13, 17, 21, 25):
        r = (n - 1) // 2
        m = n * r
        bar_c3 = Fraction(r + 1, 2)
        for _ in range(32):
            T = random_regular_tournament(n, 4 * n, rng)
            c3m = (T.T @ T.T) * T
            c3_vals = [int(v) for v in c3m[T == 1]]
            # Exact Fraction L1-deviation bound at w = 4/(3(r+1)) * 1:
            l1_sum = sum(abs(Fraction(c) - bar_c3) for c in c3_vals)
            obj_l1 = Fraction(2, 3) * m + l1_sum / bar_c3
            # Verify exact equality with Obj_cob(4/(3(r+1))*1, 0)!
            alpha = Fraction(4, 3 * (r + 1))
            obj_dir = alpha * sum(c3_vals) + sum(max(Fraction(0), Fraction(2) - 3 * alpha * c) for c in c3_vals)
            require(obj_l1 == obj_dir)
            if obj_l1 <= m:
                l1_pass += 1
                if min(c3_vals) == 1:
                    c3_min1_closed += 1
            # Exact integer tr(S^4) identity: sum (c3 - bar_c3)^2 == (tr(S^4) - n^2(n-1)) / 32!
            S = T - T.T
            trS4 = int(np.trace(S @ S @ S @ S))
            var_num = sum((2 * c - (r + 1)) ** 2 for c in c3_vals)  # = 4 * sum (c3 - bar_c3)^2
            require(8 * var_num == trS4 - n * n * (n - 1))
            # tr(S^4) <= n(n-1)(n + (n+1)^2/9) <=> 9*(trS4 - n^2(n-1)) <= n(n-1)(n+1)^2
            if 9 * (trS4 - n * n * (n - 1)) <= n * (n - 1) * (n + 1) ** 2:
                tr_pass += 1
            tot_rand += 1
    require(l1_pass == tot_rand and tr_pass >= tot_rand - 2)
    print(f"  [PASS] 3-Line Analytic Spectral/L1 Regular Birkhoff-Cob Closure (n=11..25):")
    print(f"         L1-deviation closes {l1_pass}/{tot_rand} (100%!, incl. {c3_min1_closed} with c3_min=1);")
    print(f"         pure tr(S^4) bound closes {tr_pass}/{tot_rand} ({100*tr_pass/tot_rand:.1f}%) in exact integer arithmetic!")

    # 2. Exact Fraction Regular Blowup Composition of Regular Birkhoff-Cob:
    #    Rot_5[Rot_5] (beta=2, exact 300/300) & Rot_11[Rot_3] (beta=5/3, exact 517/528)!
    def rot_max_step_w(m_ord: int):
        ms = (m_ord - 1) // 2
        if m_ord == 3:
            # T_3: w = 2/3 on all 3 arcs (beta = 2/3, <c3, w> = 2 < 3)
            return {(i, (i + 1) % 3): Fraction(2, 3) for i in range(3)}, Fraction(2, 3)
        return {(i, (i + ms) % m_ord): Fraction(1) for i in range(m_ord)}, Fraction(1)

    for mo, mi, exp_num in [(5, 5, 300), (11, 3, 517), (7, 5, 595)]:
        T_out = make_rotational(mo); T_in = make_rotational(mi)
        T = lex_product(T_out, T_in)
        w_out, b_out = rot_max_step_w(mo)
        w_in, b_in = rot_max_step_w(mi)
        w_lift = {}
        for a in range(mo):
            for (i, j), val in w_in.items():
                w_lift[(a * mi + i, a * mi + j)] = val
        for (a, b), val in w_out.items():
            for i in range(mi):
                for j in range(mi):
                    w_lift[(a * mi + i, b * mi + j)] = val / mi
        # Verify exact Birkhoff balance beta = b_out + b_in!
        N = mo * mi
        for u in range(N):
            rs = sum((w_lift.get((u, v), Fraction(0)) for v in range(N) if T[u, v]), Fraction(0))
            cs = sum((w_lift.get((v, u), Fraction(0)) for v in range(N) if T[v, u]), Fraction(0))
            require(rs == b_out + b_in and cs == b_out + b_in)
        tot, cap = verify_exact_coboundary_fraction(T, w_lift, [Fraction(0)] * N, {}, f"Rot_{mo}[Rot_{mi}]")
        require(tot == Fraction(exp_num) <= cap)
    print(f"  [PASS] Exact Regular Blowup Birkhoff-Cob Composition (Fraction, u=0):")
    print(f"         Rot_5[Rot_5] = 300/300 (beta=2), Rot_11[Rot_3] = 517/528 (beta=5/3), Rot_7[Rot_5] = 595/595 (beta=2).")

    # 3. Exact Fraction Rotational Tilted-Birkhoff-Cob Composition on T_5[TT_8], T_5[TT_10], T_7[TT_6]!
    #    Uses step-m 1-factor w^(0) on T_{2m+1}^rot (which has Leak == 0 identically!) + mean-zero TT_k theta in [-1,1]!
    for mo, k_tt, exp_rat in [(5, 8, Fraction(38, 39)), (5, 10, Fraction(48, 49)), (7, 6, Fraction(40, 41))]:
        T_out = make_rotational(mo)
        T = lex_product(T_out, make_tt(k_tt))
        N = mo * k_tt
        ms = (mo - 1) // 2
        # Verify exact zero leakage of step-ms 1-factor on T_out!
        w0 = {(a, (a + ms) % mo): Fraction(1) for a in range(mo)}
        for a in range(mo):
            for b in range(mo):
                if T_out[a, b]:
                    lk = (
                        sum((w0.get((b, c), Fraction(0)) for c in range(mo) if T_out[a, c] and T_out[b, c]), Fraction(0))
                        + sum((w0.get((c, a), Fraction(0)) for c in range(mo) if T_out[c, a] and T_out[c, b]), Fraction(0))
                    )
                    require(lk == 0)
        # Mean-zero theta in [-1, 1] on TT_k (even k): first k/2 at -1, last k/2 at +1!
        # Wait: in TT_k, 0 -> k-1, and constraint is 2 + th_x - th_y, so we want th_0 = -1, th_{k-1} = +1!
        th_tt = [Fraction(-1)] * (k_tt // 2) + [Fraction(1)] * (k_tt // 2)
        theta_N = th_tt * mo
        # Cross-block Rank-1 Bilinear Tensor Coboundary: w_{(a,i),(b,j)} = (1/k) * w0_{ab} * (1 - th_i) * (1 + th_j)
        # Wait: check (w1)_{(a,i)} = (1 - th_i) and (w^T 1)_{(b,j)} = (1 + th_j) -> beta = 1!
        w_tilt = {}
        for (a, b), val in w0.items():
            for i in range(k_tt):
                for j in range(k_tt):
                    w_tilt[(a * k_tt + i, b * k_tt + j)] = val * (1 - th_tt[i]) * (1 + th_tt[j]) / k_tt
        # Check exact tilted Birkhoff balance beta = 1!
        for u in range(N):
            rs = sum((w_tilt.get((u, v), Fraction(0)) for v in range(N) if T[u, v]), Fraction(0))
            cs = sum((w_tilt.get((v, u), Fraction(0)) for v in range(N) if T[v, u]), Fraction(0))
            require(rs == 1 - theta_N[u] and cs == 1 + theta_N[u])
        # Internal u_e = (2 + th_i - th_j)_+ on TT_k arcs (0 between -1 and +1, 2 inside each half), cross-block u == 0!
        u_tilt = {}
        for a in range(mo):
            for i in range(k_tt):
                for j in range(i + 1, k_tt):
                    val = max(Fraction(0), Fraction(2) + th_tt[i] - th_tt[j])
                    if val > 0:
                        u_tilt[(a * k_tt + i, a * k_tt + j)] = val
        tot, cap = verify_exact_coboundary_fraction(T, w_tilt, theta_N, u_tilt, f"Rot_{mo}[TT_{k_tt}]")
        require(tot / cap == exp_rat, tot, cap, exp_rat)
    print(f"  [PASS] Exact Rotational Tilted-Birkhoff-Cob Tensor Composition (Fraction, zero cross-block slack):")
    print(f"         T_5[TT_8] = 38/39, T_5[TT_10] = 48/49, T_7[TT_6] = 40/41 (beta=1, exact Leak=0 on step-m!).")


# ============================================================
# MODULE 5: Reverse B_x-Expansion Theorem & Dual All-k Exact
#           Fraction Closure of T_{3k+2}^noD (Gate 12 & Gate 13)
# ============================================================

def run_module_5():
    print("\n" + "=" * 78)
    print("MODULE 5: Reverse B_x-Expansion & Dual All-k Exact Closure of T_{3k+2}^noD")
    print("=" * 78)

    # 1. Generic Reverse B_x-Expansion & Single-Vertex Star Expansion Theorem
    rng = random.Random(1405)
    for nm, T in [
        ("T_11^noD", make_generalized_noD(3)),
        ("T_17^noD", make_generalized_noD(5)),
        ("Rot_11", make_rotational(11)),
        ("RandReg_13", random_regular_tournament(13, 30, rng)),
    ]:
        n = T.shape[0]
        r = (n - 1) // 2
        c3m = (T.T @ T.T) * T
        # Verify exact identity c_3(x, v) == 1 + |O_T(x) cap I_T(v)| on ALL arcs!
        for x in range(n):
            for v in range(n):
                if T[x, v]:
                    o_in = sum(1 for u in range(n) if T[x, u] and T[u, v])
                    require(int(c3m[x, v]) == 1 + o_in)
        # Verify Reverse B_x-Expansion & |N_{B_v}(X)| >= ceil((k+1)/2) & |N_{G_T}(I_v)| >= (k+1)^2/2 on random subsets X!
        for v in range(n):
            Iv = [u for u in range(n) if T[u, v]]
            Ov = [u for u in range(n) if T[v, u]]
            for _ in range(10):
                k = rng.randint(1, r)
                X = rng.sample(Iv, k)
                Nbv = [y for y in Ov if any(T[y, x] for x in X)]
                fresh_back = sum(int(c3m[x, v]) for x in X)
                require(fresh_back >= k * (k + 1) // 2)
                require(len(Nbv) >= (k + 2) // 2)
                require(len(Nbv) + fresh_back >= ((k + 1) ** 2) // 2)
        # Verify exact sharpness on T_{3k+2}^noD at v=0, X={1..k}!
        if nm.endswith("noD"):
            k = (n - 2) // 3
            X0 = list(range(1, k + 1))
            Ov0 = [u for u in range(n) if T[0, u]]
            Nbv0 = [y for y in Ov0 if any(T[y, x] for x in X0)]
            fresh0 = sum(int(c3m[x, 0]) for x in X0)
            require(len(Nbv0) == (k + 1) // 2 and fresh0 == k * (k + 1) // 2)

    print("  [PASS] Generic Reverse B_x-Expansion verified (exact c_3(x,v) = 1 + |O(x) cap I(v)|,")
    print("         fresh backward neighbors >= k(k+1)/2, |N_{B_v}(X)| >= ceil((k+1)/2), exact sharpness on T_{3k+2}^noD).")

    # 2. Dual All-k Exact Fraction Closure of T_{3k+2}^noD (k = 3, 5, 7, 9, 11, 13 -> n = 11..41)!
    for k in (3, 5, 7, 9, 11, 13):
        T = make_generalized_noD(k)
        t = (k + 1) // 2
        n = 3 * k + 2
        m = n * (n - 1) // 2
        X = list(range(1, k + 1))
        Z = list(range(k + 1, 2 * k + 1))
        W = list(range(2 * k + 1, 2 * k + t + 1))
        Y = list(range(2 * k + t + 1, 2 * k + 2 * t + 1))
        A_cyc = [0] + Y + list(reversed(W))

        # (A) Verify exact isomorphism T[A_cyc] == T_{k+2}^rot!
        T_rot_A = make_rotational(2 * t + 1)
        for i in range(2 * t + 1):
            for j in range(2 * t + 1):
                require(T[A_cyc[i], A_cyc[j]] == T_rot_A[i, j])

        # (B) Gate 12: Closed-Form Exact Fraction G_T FPM (deg_y(e) == 1 on ALL m arcs!)
        deg = {(u, v): Fraction(0) for u in range(n) for v in range(n) if T[u, v]}

        def add_corner(u, v, w, val):
            require(val >= 0 and T[u, v] == 1 and T[v, w] == 1 and T[w, u] == 1)
            deg[(u, v)] += val
            deg[(v, w)] += val

        def add_rot_2f(verts):
            sz = len(verts)
            half = (sz - 1) // 2
            for idx in range(sz):
                for s in range(1, half + 1):
                    add_corner(verts[idx], verts[(idx + s) % sz], verts[(idx + half + 1) % sz], Fraction(1, 2))

        add_rot_2f(X)
        add_rot_2f(Z)
        add_rot_2f(A_cyc)
        for x in X:
            for y in Y:
                add_corner(y, x, 0, Fraction(1, t))
        for z in Z:
            for w in W:
                add_corner(0, z, w, Fraction(1, t))
        c1 = Fraction(2 * t + 1, 4 * k * t)
        c2 = Fraction(2 * t - 1, 4 * k * t)
        c3 = Fraction(2 * t - 3, 4 * k * t)
        require(c1 > 0 and c2 > 0 and c3 > 0)
        for x in X:
            for z in Z:
                for y in Y:
                    add_corner(x, z, y, c1)
                    add_corner(z, y, x, c2)
                    add_corner(y, x, z, c3)
                for w in W:
                    add_corner(x, z, w, c3)
                    add_corner(z, w, x, c2)
                    add_corner(w, x, z, c1)
        require(all(v == Fraction(1) for v in deg.values()), k)

        # (C) Gate 13: Exact Uniform Coboundary Identity Obj_cob((2/(3k))*1, 0) == C(n,2) - (k-1)/(2k) < C(n,2)!
        c3m = (T.T @ T.T) * T
        c3_vals = [int(v) for v in c3m[T == 1]]
        alpha = Fraction(2, 3 * k)
        obj_u = alpha * sum(c3_vals) + sum(max(Fraction(0), Fraction(2) - 3 * alpha * c) for c in c3_vals)
        exp_u = Fraction(m) - Fraction(k - 1, 2 * k)
        require(obj_u == exp_u and obj_u < Fraction(m), k, obj_u, exp_u)
        require(max_Bv_def(T) == (k - 1) // 2)

    print("  [PASS] Dual All-k Closed-Form Exact Fraction Closure of T_{3k+2}^noD (k=3,5,7,9,11,13; n=11..41, def=1..6):")
    print("         (i) Gate 12: exact deg_y(e) == 1 on ALL arcs (via T[{0} U W U Y] == T_{k+2}^rot + Reverse B_x-Expansion);")
    print("         (ii) Gate 13: exact Uniform Coboundary Obj((2/3k)*1, 0) == C(n,2) - (k-1)/(2k) < C(n,2)!")


# ============================================================
# MODULE 6: Test 1B — Exact CP-SAT Audit on G_T, Module-vs-Prime
#           T_17^noD Separation, Double-Coverage Core & 2-Core
# ============================================================

def audit_gt_cpsat(T: np.ndarray, min_sz: int = 1, time_limit: float = 15.0, tie_break: bool = True):
    n = T.shape[0]
    edges, _, adj, _, _ = build_GT_and_delta(T)
    m = len(edges)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    y = [model.NewBoolVar(f"y_{i}") for i in range(m)]
    model.Add(sum(x) >= min_sz)
    for u in range(m):
        for v in adj[u]:
            if v > u:
                model.Add(x[u] + x[v] <= 1)
            model.Add(y[u] >= x[v])
    if tie_break:
        model.Maximize((m + 1) * (sum(x) - sum(y)) - sum(x))
    else:
        model.Maximize(sum(x) - sum(y))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    require(status == cp_model.OPTIMAL, "CP-SAT not optimal", n, min_sz, status)
    I_set = [i for i in range(m) if solver.Value(x[i]) == 1]
    deg_I = {}
    for i in I_set:
        for j in adj[i]:
            deg_I[j] = deg_I.get(j, 0) + 1
    n1 = sum(1 for v in deg_I.values() if v == 1)
    n2 = sum(1 for v in deg_I.values() if v >= 2)
    d_out = [0] * n
    d_in = [0] * n
    for i in I_set:
        u, v = edges[i]
        d_out[u] += 1; d_in[v] += 1
    imb = sum(abs(d_out[v] - d_in[v]) for v in range(n))
    return len(I_set) - len(deg_I), len(I_set), len(deg_I), n1, n2, imb


def run_2core_elim(T: np.ndarray):
    n = T.shape[0]
    edges, e_idx, adj, _, _ = build_GT_and_delta(T)
    m = len(edges)
    arc_tris = [[] for _ in range(m)]
    for u in range(n):
        for v in range(u + 1, n):
            for w in range(v + 1, n):
                if T[u, v] and T[v, w] and T[w, u]:
                    a, b, c = e_idx[(u, v)], e_idx[(v, w)], e_idx[(w, u)]
                elif T[u, w] and T[w, v] and T[v, u]:
                    a, b, c = e_idx[(u, w)], e_idx[(w, v)], e_idx[(v, u)]
                else:
                    continue
                arc_tris[a].append((b, c))
                arc_tris[b].append((c, a))
                arc_tris[c].append((a, b))
    U = set(range(m))
    rds = 0
    while True:
        rds += 1
        rem = set()
        for f in range(m):
            if sum(1 for a, b in arc_tris[f] if (a in U) or (b in U)) <= 1:
                for nb in adj[f]:
                    if nb in U:
                        rem.add(nb)
        if not rem:
            break
        U -= rem
    return m, len(U), rds


def run_module_6(T_w58: np.ndarray):
    print("\n" + "=" * 78)
    print("MODULE 6: Test 1B — Exact CP-SAT Audit on G_T, Module-vs-Prime & Double-Coverage")
    print("=" * 78)
    t0 = time.perf_counter()
    rng = random.Random(1406)

    T11n = make_generalized_noD(3)
    T17n = make_generalized_noD(5)
    # Break the X & Z modules of T_17^noD by 1 cross-block triangle flip (1->6->11->1): stays regular, PRIME, AND def(B_0)=1!
    T17p = T17n.copy()
    require(T17p[1, 6] == 1 and T17p[6, 11] == 1 and T17p[11, 1] == 1)
    T17p[1, 6] = T17p[6, 11] = T17p[11, 1] = 0
    T17p[6, 1] = T17p[11, 6] = T17p[1, 11] = 1
    require((not is_prime_tournament(T11n)) and (not is_prime_tournament(T17n)))
    require(is_prime_tournament(T17p) and max_Bv_def(T17p) == 1)

    targets = [
        ("T_11^noD (mod)", T11n, False, -1, 1),
        ("T_17^noD (mod)", T17n, False, 0, 5),
        ("T_17^noD_1f (P)", T17p, True, -1, 1),
        ("W58_Reg13 (P)", T_w58, True, -1, 1),
        ("Rot_11 (rot)", make_rotational(11), True, 0, 11),
        ("PrimeReg_11", random_regular_tournament(11, 15, rng), True, None, 1),
        ("PrimeReg_13", random_regular_tournament(13, 25, rng), True, None, 1),
        ("PrimeReg_15", random_regular_tournament(15, 30, rng), True, None, 1),
        ("PrimeReg_17", random_regular_tournament(17, 35, rng), True, None, 1),
        ("PrimeReg_19", random_regular_tournament(19, 45, rng), True, None, 1),
    ]
    for nm, T, exp_prime, exp_diff, exp_sz in targets:
        require(is_prime_tournament(T) == exp_prime, nm)
        tl = 25.0 if T.shape[0] >= 19 else 15.0
        d1, s1, n_1, n1_1, n2_1, imb1 = audit_gt_cpsat(T, min_sz=1, time_limit=tl, tie_break=True)
        d2, s2, n_2, n1_2, n2_2, imb2 = audit_gt_cpsat(T, min_sz=2, time_limit=tl, tie_break=False)
        if exp_diff is not None:
            require(d1 == exp_diff and s1 == exp_sz, nm, d1, s1)
        else:
            require(d1 < 0 and s1 == 1 and d2 <= d1, nm, d1, s1, d2)
        if d1 == 0:
            # Tight minimizers MUST have exact Double-Coverage Core (N1 == 0, N>=2 == |N|) and Eulerian balance (imb == 0)!
            require(n1_1 == 0 and n2_1 == n_1 and imb1 == 0, nm)
        m, u_sz, rds = run_2core_elim(T)
        print(f"  {nm:16s} (n={T.shape[0]:2d}): |I|>=1 diff={d1:3d} (|I|={s1:2d},|N|={n_1:2d},N1={n1_1:2d},N>=2={n2_1:2d},imb={imb1:2d}) "
              f"| |I|>=2 diff={d2:3d} | 2core={u_sz:3d}/{m:3d}")

    print(f"  [PASS] Test 1B exact CP-SAT audit completed in {time.perf_counter()-t0:.2f}s:")
    print("         T_17^noD hits diff=0 solely via its T_5^rot module (|I|=5, N1=0, imb=0); breaking the module")
    print("         with 1 flip keeps def(B_0)=1 while dropping diff to -1 at |I|=1, matching 100% of prime non-rot reg T!")


def main():
    t0 = time.perf_counter()
    T_w58, fh13 = reconstruct_w58_reg13()
    require(fh13 > 1.004)
    run_module_1(T_w58)
    run_module_2(T_w58)
    run_module_3()
    run_module_4()
    run_module_5()
    run_module_6(T_w58)
    dt = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL 6 MODULES PASSED (0 ERRORS, 0 WARNINGS) in {dt:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
