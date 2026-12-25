#!/usr/bin/env python3
r"""Standalone deterministic verifier for Wave 12 Slot 2B (Target 2B):
Regular max_v(tau*(H_k^-(v)) - d) = 0 via Bellman-Ford Layer-Cake Potential Duality,
Menger Cycle-Flower Integral Packing, Strict Submodularity, All-n 5-Regular HallPred,
Universal 2|E| High-Vertex Theorem, and All-n 4-Regular PB(5) / CH(6).

Run with:
    python -u -B -W error verify_t2b_regular_hypergraph_bellman.py
"""

import itertools
import math
import random
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from ortools.sat.python import cp_model


# ============================================================================
# Core Digraph, Exact Bellman-Ford LP, & Exact Menger / Layer-Cake Primitives
# ============================================================================

def adj_to_lists(A):
    n = len(A)
    out_n = [[j for j in range(n) if A[i][j]] for i in range(n)]
    in_n = [[i for i in range(n) if A[i][j]] for j in range(n)]
    return out_n, in_n


def transpose_A(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def check_qfree(A, k):
    M = np.array(A, dtype=np.int64)
    P = M.copy()
    for step in range(1, k + 1):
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


def balls_in(A, k):
    n = len(A)
    M = np.array(A, dtype=np.int64)
    P = M.copy()
    H = M.copy()
    for _ in range(1, k):
        P = (P @ M > 0).astype(np.int64)
        H = ((H + P) > 0).astype(np.int64)
    np.fill_diagonal(H, 0)
    return [int(H[:, v].sum()) for v in range(n)], H


def tau_star_bellman_ford(out_n, in_n, k, v):
    """Exact fractional transversal tau*(H_k^-(v)) via O(k(|V|+|A|)) Bellman-Ford LP."""
    S = [None] * (k + 1)
    S[1] = set(in_n[v])
    for t in range(2, k + 1):
        nxt = set()
        for y in S[t - 1]:
            nxt.update(in_n[y])
        S[t] = nxt
    if not S[k]:
        return 0.0, {}
    B = sorted(set().union(*S[1:]))
    b_idx = {u: i for i, u in enumerate(B)}
    num_w = len(B)
    d_idx = {}
    cur = num_w
    for t in range(1, k + 1):
        for u in sorted(S[t]):
            d_idx[(t, u)] = cur
            cur += 1
    c = np.zeros(cur)
    c[:num_w] = 1.0
    rows_A, cols_A, vals_A, rhs = [], [], [], []
    rid = 0
    for x in sorted(S[1]):
        rows_A.extend([rid, rid])
        cols_A.extend([d_idx[(1, x)], b_idx[x]])
        vals_A.extend([1.0, -1.0])
        rhs.append(0.0)
        rid += 1
    for t in range(2, k + 1):
        Stm1 = S[t - 1]
        for x in sorted(S[t]):
            for y in out_n[x]:
                if y in Stm1:
                    rows_A.extend([rid, rid, rid])
                    cols_A.extend([d_idx[(t, x)], d_idx[(t - 1, y)], b_idx[x]])
                    vals_A.extend([1.0, -1.0, -1.0])
                    rhs.append(0.0)
                    rid += 1
    bounds = [(0.0, None)] * num_w + [(None, None)] * (cur - num_w)
    for x in S[k]:
        bounds[d_idx[(k, x)]] = (1.0, None)
    A_ub = csc_matrix((vals_A, (rows_A, cols_A)), shape=(rid, cur))
    res = linprog(c, A_ub=A_ub, b_ub=np.array(rhs), bounds=bounds, method="highs")
    assert res.success, f"Bellman-Ford LP failed: {res.message}"
    w_sol = {u: float(res.x[b_idx[u]]) for u in B if res.x[b_idx[u]] > 1e-9}
    return float(res.fun), w_sol


def exact_kappa_minus_lp(A_np, v):
    """Exact reverse Hamidoune connectivity kappa^-(v) = min { b^-(R) : v in R, R cap O(v) = empty }
    via totally-unimodular LP, returning (kappa^-(v), unique minimal R_v, C_v = I(R_v) \\ R_v)."""
    n = A_np.shape[0]
    eps = 1.0 / (2.0 * n + 1.0)
    c = np.concatenate([-(1.0 - eps) * np.ones(n), np.ones(n)])
    rows, cols, vals = [], [], []
    rid = 0
    for x in range(n):
        rows.extend([rid, rid])
        cols.extend([x, n + x])
        vals.extend([1.0, -1.0])
        rid += 1
    xs, ys = np.where(A_np > 0)
    for x, y in zip(xs, ys):
        rows.extend([rid, rid])
        cols.extend([int(y), n + int(x)])
        vals.extend([1.0, -1.0])
        rid += 1
    A_ub = csc_matrix((vals, (rows, cols)), shape=(rid, 2 * n))
    b_ub = np.zeros(rid)
    bounds = [(0.0, 1.0)] * (2 * n)
    bounds[v] = (1.0, 1.0)
    for u in np.where(A_np[v] > 0)[0]:
        bounds[int(u)] = (0.0, 0.0)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success
    r = np.round(res.x[:n]).astype(int)
    R = {x for x in range(n) if r[x] == 1}
    assert v in R and all(A_np[v, x] == 0 for x in R)
    C = {x for y in R for x in range(n) if A_np[x, y] and x not in R}
    return len(C), R, C


def kappa_minus_and_flower(out_m, in_m, v, n):
    """Exact Konig-Ore / Menger bipartite matching computation of kappa^-(v)
    AND explicit extraction of kappa^-(v) pairwise internally vertex-disjoint
    directed paths from O(v) to I(v) in D - v (a kappa^-(v)-cycle flower at v!)."""
    Iv_m = in_m[v]
    Ov_m = out_m[v]
    Yv_m = ((1 << n) - 1) ^ ((1 << v) | Iv_m)
    Mv_m = Yv_m & ~Ov_m
    match_y = [-1] * n
    mm = Mv_m
    while mm:
        lsb = mm & -mm
        u = lsb.bit_length() - 1
        mm ^= lsb
        match_y[u] = u
    matched_Iv = 0
    mm = Iv_m
    while mm:
        lsb = mm & -mm
        start_x = lsb.bit_length() - 1
        mm ^= lsb
        vis = 0

        def dfs(x):
            nonlocal vis
            cand = (((1 << x) | in_m[x]) & Yv_m) & ~vis
            while cand:
                b = cand & -cand
                y = b.bit_length() - 1
                cand ^= b
                if vis & b:
                    continue
                vis |= b
                mx = match_y[y]
                if mx == -1 or dfs(mx):
                    match_y[y] = x
                    return True
            return False

        if dfs(start_x):
            matched_Iv += 1

    # Invert matching on X_v -> Y_v to extract vertex-disjoint paths from O(v) to I(v)
    match_x = [-1] * n
    for y in range(n):
        if match_y[y] != -1:
            match_x[match_y[y]] = y
    paths = []
    mm = Iv_m
    while mm:
        lsb = mm & -mm
        x = lsb.bit_length() - 1
        mm ^= lsb
        if match_x[x] == -1:
            continue
        rev_path = [x]
        cur = match_x[x]
        while True:
            rev_path.append(cur)
            if (Ov_m >> cur) & 1:
                break
            cur = match_x[cur]
        paths.append(list(reversed(rev_path)))
    assert len(paths) == matched_Iv
    return matched_Iv, paths


def verify_layer_cake_fraction(A, k, v, w_frac):
    """Exact zero-float rational verification of Theorem 1A (Bellman-Ford Layer-Cake):
    Given w_frac >= 0 hitting every backward k-walk into v with weight >= 1,
    compute exact potential phi(u) in Q cap [0, 1] and verify the finite telescoping sum
      kappa^-(v) <= sum_j (t_j - t_{j-1}) * b^-(R_{t_j}) <= sum_x w_frac[x]."""
    n = len(A)
    out_n, in_n = adj_to_lists(A)
    # Exact Bellman-Ford DP up to k-1 steps (plus cap 1)
    phi = [Fraction(1)] * n
    phi[v] = Fraction(0)
    # Relax k times
    for _ in range(k):
        new_phi = phi[:]
        for x in range(n):
            for y in out_n[x]:
                cand = w_frac.get(x, Fraction(0)) + phi[y]
                if cand < new_phi[x]:
                    new_phi[x] = cand
        phi = new_phi
    # Verify phi[v] == 0 and phi[u] == 1 for all u in O(v)
    assert phi[v] == Fraction(0)
    for u in out_n[v]:
        assert phi[u] == Fraction(1), f"QFree({k}) violated: phi[{u}]={phi[u]} < 1"
    # Verify Bellman-Ford inequality phi[x] <= w[x] + phi[y] for all arcs x -> y
    for x in range(n):
        for y in out_n[x]:
            assert phi[x] <= w_frac.get(x, Fraction(0)) + phi[y]
    # Finite telescoping layer-cake sum over sorted distinct values 0 = t_0 < t_1 < ... < t_m = 1
    ts = sorted(set(phi) | {Fraction(0), Fraction(1)})
    lc_sum = Fraction(0)
    min_b = n
    for idx in range(1, len(ts)):
        tj = ts[idx]
        dt = tj - ts[idx - 1]
        Rt = {u for u in range(n) if phi[u] < tj}
        assert v in Rt and all(u not in Rt for u in out_n[v])
        bdry = {x for y in Rt for x in in_n[y] if x not in Rt}
        b_val = len(bdry)
        if b_val < min_b:
            min_b = b_val
        lc_sum += dt * b_val
    total_w = sum(w_frac.values(), Fraction(0))
    assert Fraction(min_b) <= lc_sum <= total_w
    return min_b, lc_sum, total_w


# ============================================================================
# Graph Constructors (W19, W34, W40, W43 §§2-4, Circulants, Non-Abelian Cayley)
# ============================================================================

def circulant(n, shifts):
    return [[1 if (j - i) % n in shifts else 0 for j in range(n)] for i in range(n)]


def W_d_L(d, L):
    sz = 2 * d - 1
    N = L * sz
    A = [[0] * N for _ in range(N)]
    for r in range(L):
        base = r * sz
        nxt = ((r + 1) % L) * sz
        for i in range(d):
            A[base + i][base + (i + 1) % d] = 1
        for i in range(d):
            for j in range(d, sz):
                A[base + i][base + j] = 1
        for j in range(d, sz):
            for i in range(d):
                A[base + j][nxt + i] = 1
    return A


def build_T11_obs():
    A = [[0] * 11 for _ in range(11)]
    u = 0
    A_s = [1, 2, 3]
    R1 = [4, 5]
    B2 = [6, 7, 8]
    R2 = [9, 10]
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
    return A


def w43_sharp(k, r, a, h):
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
    A = [[0] * N for _ in range(N)]

    def join(xs, ys):
        for u in xs:
            for v in ys:
                A[u][v] = 1

    def internal(blk, q):
        m = len(blk)
        for i, u in enumerate(blk):
            for step in range(1, q + 1):
                A[u][blk[(i + step) % m]] = 1

    rr, other = w[0][:r], w[0][r:]
    for left, right in zip(w, w[1:]):
        join(left, right)
    for left, right in zip(x, x[1:] + [rr]):
        join(left, right)
        join(left, z[0])
    for i, blk in enumerate(z):
        q = r - int(i == 0 or (i == k - 1 and k >= 3))
        internal(blk, q)
        if i == k - 1:
            break
        if 1 <= i <= k - 3:
            for j, u in enumerate(blk):
                for l_idx, v in enumerate(z[i + 1]):
                    if l_idx != j:
                        A[u][v] = 1
        else:
            join(blk, z[i + 1])
    p = h + (1 if k == 2 else k - 2)
    for i, u in enumerate(z[-2]):
        for j in range(p):
            A[u][rr[(p * i + j) % r]] = 1
    for i, u in enumerate(z[-1]):
        for j, v in enumerate(other):
            if k != 2 or j != i:
                A[u][v] = 1
        A[u][rr[i % r]] = 1
    in_deg = [sum(A[u][v] for u in range(N)) for v in range(N)]
    demands = [(v, d - in_deg[v]) for blk in x + [z[0], w[0]] for v in blk]
    cursor = 0
    for v, slots in demands:
        for j in range(slots):
            A[w[-1][(cursor + j) % d]][v] = 1
        cursor += slots
    assert cursor == d * d
    S = [v for blk in w + x for v in blk]
    return A, S


def w43_uncross(k, r, p_loss, length):
    cur = 0

    def mk(sz):
        nonlocal cur
        res = list(range(cur, cur + sz))
        cur += sz
        return res

    half = k // 2 + 1
    layers_blks = []
    for _ in range(length):
        blks = [mk(r - (p_loss if i % 2 == 0 else 0)) for i in range(2 * half)]
        layers_blks.append(blks)
    N = cur
    A = [[0] * N for _ in range(N)]
    layers = []
    for blks in layers_blks:
        for i, blk in enumerate(blks):
            nxt = blks[(i + 1) % len(blks)]
            for u in blk:
                for v in nxt:
                    A[u][v] = 1
            if i % 2:
                m = len(blk)
                for idx, u in enumerate(blk):
                    for step in range(1, p_loss + 1):
                        A[u][blk[(idx + step) % m]] = 1
        layers.append([v for b in blks for v in b])
    for i, layer in enumerate(layers):
        nxt = layers[(i + 1) % length]
        for u in layer:
            for v in nxt:
                A[u][v] = 1
    return A, layers[0]


def w43_tiny(k, r, d, gaps=2):
    a = d - r
    t = k * r + 1
    cur = 0

    def mk(sz):
        nonlocal cur
        res = list(range(cur, cur + sz))
        cur += sz
        return res

    w = [mk(d) for _ in range(gaps * (k + 2))]
    cz = []
    for idx in range(len(w)):
        if idx % (k + 2) == k + 1:
            cz.append((idx, mk(a), mk(t)))
    N = cur
    A = [[0] * N for _ in range(N)]
    cz_map = {idx: (c, z) for idx, c, z in cz}
    for idx, left in enumerate(w):
        right = w[(idx + 1) % len(w)]
        if idx not in cz_map:
            for u in left:
                for v in right:
                    A[u][v] = 1
        else:
            c, z = cz_map[idx]
            for i in range(d):
                for j in range(r):
                    A[left[i]][right[(i + j) % d]] = 1
            for u in left:
                for v in c:
                    A[u][v] = 1
            for u in c:
                for v in z:
                    A[u][v] = 1
            for i in range(t):
                for step in range(1, r + 1):
                    A[z[i]][z[(i + step) % t]] = 1
            for i in range(a):
                omitted = {(i + j) % d for j in range(t)}
                for col in range(d):
                    if col not in omitted:
                        A[c[i]][right[col]] = 1
                for j in range(t):
                    A[z[j]][right[(i + j) % d]] = 1
    _, c0, z0 = cz[0]
    bad_set = set(c0) | set(z0)
    S = [v for v in range(N) if v not in bad_set]
    return A, S


def adj_to_masks(A):
    n = len(A)
    out_m = [0] * n
    in_m = [0] * n
    for i in range(n):
        for j in range(n):
            if A[i][j]:
                out_m[i] |= (1 << j)
                in_m[j] |= (1 << i)
    return out_m, in_m


# ============================================================================
# Section 1: Stage 1 Regular tau* & kappa^- Kill-Test Census + SA
# ============================================================================

def section1_stage1_census():
    print("=== SECTION 1: STAGE 1 REGULAR tau*(H_k^-(v)) & kappa^-(v) KILL-TEST CENSUS ===")
    A_sh2, S_sh2 = w43_sharp(2, 6, 19, 3)
    A_un2, S_un2 = w43_uncross(2, 3, 1, 3)
    A_un3, S_un3 = w43_uncross(3, 4, 1, 4)
    A_ti2, S_ti2 = w43_tiny(2, 1, 4, 2)
    A_ti3, S_ti3 = w43_tiny(3, 1, 5, 2)
    A_ti4, S_ti4 = w43_tiny(4, 1, 6, 2)

    benchmarks = [
        ("W19 C_7^{1,2}", circulant(7, [1, 2]), 3, 2),
        ("W19 C_9^{1,2}", circulant(9, [1, 2]), 4, 2),
        ("W34 W_3^(3)", W_d_L(3, 3), 2, 3),
        ("W34 W_4^(4)", W_d_L(4, 4), 2, 4),
        ("W34 W_4^(4) k=3", W_d_L(4, 4), 3, 4),
        ("W34 W_5^(5) k=3", W_d_L(5, 5), 3, 5),
        ("W34 W_5^(5) k=4", W_d_L(5, 5), 4, 5),
        ("W40 T11_obs rev", transpose_A(build_T11_obs()), 2, 5),
        ("W43 §2 sharp(2,6,19,3) rev", transpose_A(A_sh2), 2, 25),
        ("W43 §3 uncross(2,3,1,3) rev", transpose_A(A_un2), 2, 13),
        ("W43 §3 uncross(3,4,1,4) rev", transpose_A(A_un3), 3, 18),
        ("W43 §4 tiny(2,1,4,2) rev", transpose_A(A_ti2), 2, 4),
        ("W43 §4 tiny(3,1,5,2) rev", transpose_A(A_ti3), 3, 5),
        ("W43 §4 tiny(4,1,6,2) rev", transpose_A(A_ti4), 4, 6),
    ]
    for name, A, k, d in benchmarks:
        n = len(A)
        ok, bad_st = check_qfree(A, k)
        assert ok, f"{name} failed QFree({k}) at step {bad_st}"
        out_n, in_n = adj_to_lists(A)
        out_m, in_m = adj_to_masks(A)
        kappas = [kappa_minus_and_flower(out_m, in_m, v, n)[0] for v in range(n)]
        # Cross-verify LP vs bitmask Menger on first 5 vertices
        A_np = np.array(A, dtype=np.int8)
        for v in range(min(5, n)):
            k_lp, _, _ = exact_kappa_minus_lp(A_np, v)
            assert k_lp == kappas[v]
        # Compute tau* on all vertices (or representative orbit if large)
        taus = [tau_star_bellman_ford(out_n, in_n, k, v)[0] for v in range(n)]
        for v in range(n):
            assert kappas[v] <= taus[v] + 1e-7, f"Thm 1 violated on {name} v={v}"
        assert max(kappas) == d and abs(max(taus) - d) < 1e-6
        n_full_k = sum(1 for x in kappas if x == d)
        n_full_t = sum(1 for x in taus if abs(x - d) < 1e-6)
        print(f"  {name:28s} (n={n:3d},d={d:2d},k={k}) | kappa in [{min(kappas):2d},{max(kappas):2d}] ({n_full_k:3d}/{n:3d}) | tau* in [{min(taus):5.2f},{max(taus):5.2f}] ({n_full_t:3d}/{n:3d})")

    # Cayley sweep (Abelian circulants + Non-Abelian Cayley) confirming Corollary 1!
    rng = random.Random(2026)
    abelian_tested = 0
    for k in (3, 4, 5):
        for n in range(3 * k + 1, 31):
            for _ in range(10):
                d_tgt = rng.randint(2, min(7, (n - 1) // 2))
                cand = list(range(1, n))
                rng.shuffle(cand)
                S = []
                for s in cand:
                    if len(S) == d_tgt:
                        break
                    S_try = S + [s]
                    cur = set(S_try)
                    ok = (0 not in cur)
                    for _ in range(1, k):
                        if not ok:
                            break
                        nxt = set()
                        for x in cur:
                            for y in S_try:
                                z = (x + y) % n
                                if z == 0:
                                    ok = False
                                    break
                                nxt.add(z)
                            if not ok:
                                break
                        cur = nxt
                    if ok:
                        S = S_try
                if len(S) < 2:
                    continue
                d_act = len(S)
                A = circulant(n, S)
                out_m, in_m = adj_to_masks(A)
                kv, paths = kappa_minus_and_flower(out_m, in_m, 0, n)
                assert kv == d_act
                # Verify explicit d_act pairwise vertex-disjoint backward k-paths ending at 0!
                used = set()
                for p in paths:
                    assert len(p) >= k, f"Cycle length < k+1 on QFree({k})!"
                    tail = p[-k:]
                    assert len(set(tail)) == k and used.isdisjoint(tail)
                    for i in range(k - 1):
                        assert A[tail[i]][tail[i + 1]] == 1
                    assert A[tail[-1]][0] == 1
                    used.update(tail)
                abelian_tested += 1

    # Non-Abelian Cayley groups: S_4 (24), Z_7 x| Z_3 (21), Z_5 x| Z_4 (20), Heis_3(F_3) (27)
    groups = {}
    perms = list(itertools.permutations(range(4)))
    pidx = {p: i for i, p in enumerate(perms)}
    groups["S4(24)"] = [[pidx[tuple(p[q[x]] for x in range(4))] for q in perms] for p in perms]
    elts = [(a, b) for a in range(7) for b in range(3)]
    eidx = {e: i for i, e in enumerate(elts)}
    groups["Z7xZ3(21)"] = [[eidx[((a + pow(2, b, 7) * c) % 7, (b + d) % 3)] for (c, d) in elts] for (a, b) in elts]
    elts = [(a, b) for a in range(5) for b in range(4)]
    eidx = {e: i for i, e in enumerate(elts)}
    groups["Z5xZ4(20)"] = [[eidx[((a + pow(2, b, 5) * c) % 5, (b + d) % 4)] for (c, d) in elts] for (a, b) in elts]
    elts = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    eidx = {e: i for i, e in enumerate(elts)}
    groups["Heis3(27)"] = [[eidx[((x + a) % 3, (y + b) % 3, (z + c + x * b) % 3)] for (a, b, c) in elts] for (x, y, z) in elts]

    nonab_tested = 0
    for gname, mul in groups.items():
        n = len(mul)
        ident = [i for i in range(n) if all(mul[i][j] == j for j in range(n))][0]
        for k in (3, 4):
            valid = []
            for x in range(n):
                if x == ident:
                    continue
                cur = x
                ok = True
                for _ in range(1, k):
                    cur = mul[cur][x]
                    if cur == ident:
                        ok = False
                        break
                if ok:
                    valid.append(x)
            if len(valid) < 2:
                continue
            for _ in range(25):
                d_tgt = rng.randint(2, min(6, len(valid)))
                cand = valid[:]
                rng.shuffle(cand)
                S = []
                for x in cand:
                    if len(S) == d_tgt:
                        break
                    S_try = S + [x]
                    cur = set(S_try)
                    ok = (ident not in cur)
                    for _ in range(1, k):
                        if not ok:
                            break
                        nxt = set()
                        for a in cur:
                            for b in S_try:
                                c = mul[a][b]
                                if c == ident:
                                    ok = False
                                    break
                                nxt.add(c)
                            if not ok:
                                break
                        cur = nxt
                    if ok:
                        S = S_try
                if len(S) < 2:
                    continue
                d_act = len(S)
                A = [[0] * n for _ in range(n)]
                for i in range(n):
                    for s in S:
                        A[i][mul[i][s]] = 1
                out_m, in_m = adj_to_masks(A)
                kv, paths = kappa_minus_and_flower(out_m, in_m, ident, n)
                assert kv == d_act
                used = set()
                for p in paths:
                    assert len(p) >= k
                    tail = p[-k:]
                    assert len(set(tail)) == k and used.isdisjoint(tail)
                    used.update(tail)
                nonab_tested += 1
    print(f"  Corollary 1 Integral k-Path Packing verified: {abelian_tested} Abelian + {nonab_tested} Non-Abelian Cayley QFree(k) (100% pass, 0 viols!)")

    # Warm-started smooth-margin SA spot check on d=5,6,7 regular QFree(2) HallPred
    def smooth_margin(in_m, v, d):
        Iv_m = in_m[v]
        forb = Iv_m | (1 << v)
        Iv = []
        m = Iv_m
        while m:
            lsb = m & -m
            Iv.append(lsb.bit_length() - 1)
            m ^= lsb
        adj = [in_m[x] & ~forb for x in Iv]
        best = 999
        unions = [0] * (1 << d)
        for mask in range(1, 1 << d):
            lsb = mask & -mask
            i = lsb.bit_length() - 1
            u = unions[mask ^ lsb] | adj[i]
            unions[mask] = u
            sz = mask.bit_count()
            if sz >= 3:
                val = u.bit_count() - sz
                if val < best:
                    best = val
        return best

    for label, A0, d in [
        ("SA T11_obs rev (n=11,d=5)", transpose_A(build_T11_obs()), 5),
        ("SA W_5^(2) (n=18,d=5)", W_d_L(5, 2), 5),
        ("SA W_6^(2) (n=22,d=6)", W_d_L(6, 2), 6),
    ]:
        n = len(A0)
        out_m, in_m = adj_to_masks(A0)
        out_l = [[j for j in range(n) if A0[i][j]] for i in range(n)]
        margs = [smooth_margin(in_m, v, d) for v in range(n)]
        cur_bad = sum(1 for x in margs if x < 0)
        best_bad = cur_bad
        cur_e = sum(0.0 if m < 0 else (1.0 + 0.35 * m) for m in margs)
        for step in range(2500):
            temp = 0.6 * ((0.03 / 0.6) ** (step / 2500.0))
            u1 = rng.randrange(n)
            v1 = out_l[u1][rng.randrange(d)]
            u2 = rng.randrange(n)
            if u2 == u1 or u2 == v1:
                continue
            v2 = out_l[u2][rng.randrange(d)]
            if v2 == v1 or v2 == u1 or v2 == u2:
                continue
            if ((out_m[u1] >> v2) & 1) or ((out_m[v2] >> u1) & 1) or ((out_m[u2] >> v1) & 1) or ((out_m[v1] >> u2) & 1):
                continue
            aff = (1 << v1) | (1 << v2) | out_m[v1] | out_m[v2]
            out_m[u1] ^= (1 << v1) | (1 << v2)
            out_m[u2] ^= (1 << v2) | (1 << v1)
            in_m[v1] ^= (1 << u1) | (1 << u2)
            in_m[v2] ^= (1 << u2) | (1 << u1)
            diffs = []
            de = 0.0
            db = 0
            mm = aff
            while mm:
                lsb = mm & -mm
                v = lsb.bit_length() - 1
                mm ^= lsb
                nm = smooth_margin(in_m, v, d)
                om = margs[v]
                if nm != om:
                    diffs.append((v, nm))
                    de += (0.0 if nm < 0 else (1.0 + 0.35 * nm)) - (0.0 if om < 0 else (1.0 + 0.35 * om))
                    db += (1 if nm < 0 else 0) - (1 if om < 0 else 0)
            if de <= 0 or rng.random() < math.exp(-de / temp):
                for v, nm in diffs:
                    margs[v] = nm
                cur_e += de
                cur_bad += db
                out_l[u1].remove(v1)
                out_l[u1].append(v2)
                out_l[u2].remove(v2)
                out_l[u2].append(v1)
                if cur_bad > best_bad:
                    best_bad = cur_bad
            else:
                out_m[u1] ^= (1 << v1) | (1 << v2)
                out_m[u2] ^= (1 << v2) | (1 << v1)
                in_m[v1] ^= (1 << u1) | (1 << u2)
                in_m[v2] ^= (1 << u2) | (1 << u1)
        assert best_bad < n
        print(f"  {label:28s}: max_bad={best_bad:2d}/{n:2d} ({best_bad/n:.3f}) < 1.0 (0 all-bad kills)")


# ============================================================================
# Section 2: Global Bellman-Ford Potential Matrix W_{v,u} & Layer-Cake Certs
# ============================================================================

def section2_layer_cake_and_matrix_audit():
    print("\n=== SECTION 2: EXACT RATIONAL BELLMAN-FORD LAYER-CAKE & POTENTIAL MATRIX AUDIT ===")
    # 2A. Exact zero-float Fraction verification of Theorem 1A (Bellman-Ford Layer-Cake)
    lc_cases = [
        ("C_11^{1,2,4} (k=3, d=3)", circulant(11, [1, 2, 4]), 3, 0),
        ("C_15^{1,2,4,8} (k=3, d=4)", circulant(15, [1, 2, 4, 8]), 3, 0),
        ("C_19^{3,4,5,6,18} (k=3, d=5)", circulant(19, [3, 4, 5, 6, 18]), 3, 0),
        ("T11_obs rev v=0 (k=2, d=5)", transpose_A(build_T11_obs()), 2, 0),
        ("W_4^(4) v=4 (k=3, d=4)", W_d_L(4, 4), 3, 4),
        ("W_5^(5) v=5 (k=4, d=5)", W_d_L(5, 5), 4, 5),
    ]
    for name, A, k, v in lc_cases:
        out_n, in_n = adj_to_lists(A)
        t_val, w_flt = tau_star_bellman_ford(out_n, in_n, k, v)
        # Convert optimal LP cover to exact rationals with small denominator (12) and verify exact feasibility
        w_frac = {u: Fraction(val).limit_denominator(120) for u, val in w_flt.items()}
        min_b, lc_sum, tot_w = verify_layer_cake_fraction(A, k, v, w_frac)
        A_np = np.array(A, dtype=np.int8)
        kv, _, _ = exact_kappa_minus_lp(A_np, v)
        assert kv <= min_b and Fraction(kv) <= lc_sum <= tot_w
        print(f"  Layer-Cake EXACT Q | {name:28s}: kappa^-={kv} <= min_b={min_b} <= int_b={float(lc_sum):.4f} <= sum_w={tot_w}")

    # 2B. Global Potential Matrix W_{v,u} & Multi-Root (2.3) audit
    for name, A, k, d in [
        ("T11_obs rev (k=2, d=5)", transpose_A(build_T11_obs()), 2, 5),
        ("W_4^(4) (k=3, d=4)", W_d_L(4, 4), 3, 4),
        ("W_5^(5) (k=4, d=5)", W_d_L(5, 5), 4, 5),
    ]:
        n = len(A)
        out_n, in_n = adj_to_lists(A)
        W = np.zeros((n, n))
        for v in range(n):
            _, w = tau_star_bellman_ford(out_n, in_n, k, v)
            for u, val in w.items():
                W[v, u] = val
        row_s = W.sum(axis=1)
        col_s = W.sum(axis=0)
        print(f"  Global W matrix | {name:22s}: mean(row)={row_s.mean():.4f}, row in [{row_s.min():.3f},{row_s.max():.3f}], col in [{col_s.min():.3f},{col_s.max():.3f}]")


# ============================================================================
# Section 3: Theorem 2 (Strict Submodularity, D_10 Refutation, 3-Reg CP-SAT)
# ============================================================================

def section3_theorem2_and_d10():
    print("\n=== SECTION 3: THEOREM 2 (STRICT SUBMODULARITY, 10v D_10 REFUTATION, & 3-REG CP-SAT) ===")
    # 3A. Exact integer certificate for D_10 (delta^+ = 3, all kappa^+(v) = 2 < 3 = tau*(H_2^+(v)))
    D10 = [
        [0, 0, 0, 1, 1, 0, 1, 0, 0, 0],
        [1, 0, 0, 1, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
        [0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
        [0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 1, 0, 1, 0],
        [0, 1, 0, 1, 0, 0, 0, 0, 0, 1],
        [0, 0, 0, 0, 1, 1, 1, 0, 0, 0],
        [1, 0, 0, 1, 0, 0, 0, 0, 0, 1],
        [1, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    ]
    n = 10
    ok, _ = check_qfree(D10, 2)
    assert ok and is_strongly_connected(D10)
    d_out = [sum(row) for row in D10]
    d_in = [sum(D10[i][j] for i in range(n)) for j in range(n)]
    assert d_out == [3] * 10 and d_in == [4, 2, 2, 5, 2, 4, 5, 2, 2, 2]
    # Compute forward kappa^+(v) = reverse kappa^-(v) on D10^T
    D10T = transpose_A(D10)
    D10T_np = np.array(D10T, dtype=np.int8)
    out_mT, in_mT = adj_to_masks(D10T)
    out_nT, in_nT = adj_to_lists(D10T)
    Ks = {}
    dKs = {}
    for x in range(n):
        kp, Kx, dKx = exact_kappa_minus_lp(D10T_np, x)
        km_bm, _ = kappa_minus_and_flower(out_mT, in_mT, x, n)
        assert kp == km_bm == 2
        t2, _ = tau_star_bellman_ford(out_nT, in_nT, 2, x)
        assert abs(t2 - 3.0) < 1e-6
        Ks[x], dKs[x] = Kx, dKx
    # Verify Strict Submodularity Theorem 2A on D10: at x* minimizing |K_x|, K_y u K_{x*} = V!
    min_sz = min(len(Ks[x]) for x in range(n))
    assert min_sz == 4
    for xs in [x for x in range(n) if len(Ks[x]) == min_sz]:
        for y in range(n):
            if D10[xs][y] and y in Ks[xs]:
                assert xs in dKs[y] and len(Ks[xs] | Ks[y]) == n
    print(f"  D_10 EXACT CERT: SC QFree(2), d^+=[3]*10, d^-={d_in}, ALL kappa^+(v)=2 < 3=tau*(H_2^+(v)), Strict Submodularity K_y u K_x*=V VERIFIED!")

    # 3B. Sanity check Theorem 2B (delta^+ >= 2 => exists v, kappa^+(v) >= 2) via CP-SAT n=5..9
    for nv in range(5, 10):
        mod = cp_model.CpModel()
        M = [[mod.NewBoolVar(f"m_{i}_{j}") if i != j else None for j in range(nv)] for i in range(nv)]
        for i in range(nv):
            for j in range(i + 1, nv):
                mod.Add(M[i][j] + M[j][i] <= 1)
            mod.Add(sum(M[i][j] for j in range(nv) if j != i) >= 2)
        for v in range(nv):
            X = [mod.NewBoolVar(f"x_{v}_{u}") for u in range(nv)]
            C = [mod.NewBoolVar(f"c_{v}_{u}") for u in range(nv)]
            mod.Add(X[v] == 1)
            mod.Add(C[v] == 0)
            for u in range(nv):
                if u != v:
                    mod.Add(X[u] + M[u][v] <= 1)
                    mod.Add(X[u] + C[u] <= 1)
            for u in range(nv):
                for w in range(nv):
                    if u != w:
                        mod.Add(X[u] + M[u][w] - X[w] - C[w] <= 1)
            mod.Add(sum(C) <= 1)
        sv = cp_model.CpSolver()
        sv.parameters.num_search_workers = 4
        assert sv.Solve(mod) == cp_model.INFEASIBLE
    print("  Theorem 2B CP-SAT sanity check (delta^+ >= 2, all kappa^+ <= 1, n=5..9): ALL INFEASIBLE!")

    # 3C. Theorem 2D: Partition-fixed 3-regular QFree(2) all kappa^+ <= 2 INFEASIBLE for ALL n=15..18!
    def check_3reg_part(b_sz, a_sz, c_sz):
        nv = a_sz + b_sz + c_sz
        B = list(range(0, b_sz))
        C = list(range(b_sz, b_sz + c_sz))
        A = list(range(b_sz + c_sz, nv))
        x0, u1, y0, z1, z2 = 0, 1, b_sz, b_sz + c_sz, b_sz + c_sz + 1
        mod = cp_model.CpModel()
        M = [[mod.NewBoolVar(f"m_{i}_{j}") if i != j else None for j in range(nv)] for i in range(nv)]
        for i in range(nv):
            for j in range(i + 1, nv):
                mod.Add(M[i][j] + M[j][i] <= 1)
            mod.Add(sum(M[i][j] for j in range(nv) if j != i) == 3)
            mod.Add(sum(M[j][i] for j in range(nv) if j != i) == 3)
        mod.Add(M[x0][y0] == 1)
        for u in B + C:
            for w in A:
                if w not in (z1, z2):
                    mod.Add(M[u][w] == 0)
            if u != x0:
                mod.Add(M[u][x0] == 0)
        for u in A + C:
            for w in B:
                if w not in (x0, u1):
                    mod.Add(M[u][w] == 0)
            if u != y0:
                mod.Add(M[u][y0] == 0)
        mod.Add(sum(M[u][z1] for u in B + C) >= 1)
        mod.Add(sum(M[u][z2] for u in B + C) >= 1)
        mod.Add(sum(M[u][u1] for u in A + C) >= 1)
        for v in range(nv):
            if v in (x0, y0):
                continue
            X = [mod.NewBoolVar(f"x_{v}_{u}") for u in range(nv)]
            Cv = [mod.NewBoolVar(f"c_{v}_{u}") for u in range(nv)]
            mod.Add(X[v] == 1)
            mod.Add(Cv[v] == 0)
            for u in range(nv):
                if u != v:
                    mod.Add(X[u] + M[u][v] <= 1)
                    mod.Add(X[u] + Cv[u] <= 1)
            for u in range(nv):
                for w in range(nv):
                    if u != w:
                        mod.Add(X[u] + M[u][w] - X[w] - Cv[w] <= 1)
            mod.Add(sum(Cv) <= 2)
        sv = cp_model.CpSolver()
        sv.parameters.num_search_workers = 4
        st = sv.Solve(mod)
        assert st == cp_model.INFEASIBLE
        return sv.WallTime()

    parts_15_18 = [
        (7, 7, 1), (7, 7, 2), (7, 8, 1),
        (7, 7, 3), (7, 8, 2), (7, 9, 1), (8, 8, 1),
        (7, 7, 4), (7, 8, 3), (8, 8, 2), (7, 10, 1),
    ]
    t_tot = sum(check_3reg_part(b, a, c) for b, a, c in parts_15_18)
    print(f"  Theorem 2D CP-SAT cert: ALL 11 valid partitions for 3-reg QFree(2) all kappa^+<=2 (n=15..18) INFEASIBLE [{t_tot:.2f}s total]!")

    # 3D. Multi-orbit Z_L CP-SAT certs for all-fail kappa^- < d (d=2..5)
    def check_m_orbit_kappa(m_orb, L, d):
        mod = cp_model.CpModel()
        E = [[[mod.NewBoolVar(f"e_{a}_{b}_{s}") for s in range(L)] for b in range(m_orb)] for a in range(m_orb)]
        for a in range(m_orb):
            mod.Add(E[a][a][0] == 0)
        for a in range(m_orb):
            for b in range(a, m_orb):
                for s in range(L):
                    if a == b and s == 0:
                        continue
                    if a == b and (2 * s) % L == 0:
                        mod.Add(E[a][a][s] == 0)
                        continue
                    if a == b and s > L - s:
                        continue
                    mod.Add(E[a][b][s] + E[b][a][(-s) % L] <= 1)
        for a in range(m_orb):
            mod.Add(sum(E[a][b][s] for b in range(m_orb) for s in range(L)) == d)
            mod.Add(sum(E[b][a][s] for b in range(m_orb) for s in range(L)) == d)

        def arc(z1, a, z2, b):
            return E[a][b][(z2 - z1) % L]

        for rep in range(m_orb):
            R = [[mod.NewBoolVar(f"r_{rep}_{z}_{a}") for a in range(m_orb)] for z in range(L)]
            C = [[mod.NewBoolVar(f"c_{rep}_{z}_{a}") for a in range(m_orb)] for z in range(L)]
            mod.Add(R[0][rep] == 1)
            mod.Add(C[0][rep] == 0)
            for z in range(L):
                for a in range(m_orb):
                    if z == 0 and a == rep:
                        continue
                    mod.Add(R[z][a] + arc(0, rep, z, a) <= 1)
                    mod.Add(R[z][a] + C[z][a] <= 1)
            for z1 in range(L):
                for a1 in range(m_orb):
                    for z2 in range(L):
                        for a2 in range(m_orb):
                            if z1 == z2 and a1 == a2:
                                continue
                            mod.Add(arc(z1, a1, z2, a2) + R[z2][a2] - R[z1][a1] - C[z1][a1] <= 1)
            mod.Add(sum(C[z][a] for z in range(L) for a in range(m_orb)) <= d - 1)
        sv = cp_model.CpSolver()
        sv.parameters.num_search_workers = 4
        assert sv.Solve(mod) == cp_model.INFEASIBLE
        return sv.WallTime()

    orb_cases = [(2, 7, 3), (3, 5, 3), (4, 4, 3), (2, 8, 4), (3, 5, 4), (2, 9, 5), (3, 5, 5), (2, 9, 6)]
    t_orb = sum(check_m_orbit_kappa(m, L, d) for m, L, d in orb_cases)
    print(f"  Multi-orbit Z_L all-fail kappa^- < d ({len(orb_cases)} certs through d=6, n=18): ALL INFEASIBLE [{t_orb:.2f}s total]!")


# ============================================================================
# Section 4: Theorems 3 & 4 (Unrestricted delta^- <= 4 & All-n 5-Reg HallPred)
# ============================================================================

def section4_theorems3_and_4():
    print("\n=== SECTION 4: THEOREMS 3 & 4 (4-VERTEX ARC LEMMA, delta^- <= 4, & 5-REG HallPred) ===")
    # 4A. Exhaustive check of Theorem 3A (4-Vertex delta^- >= 1 Arc Lemma) across all 3^6 = 729 QFree(2) 4v digraphs
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    checked_delta1 = 0
    for choices in itertools.product((0, 1, 2), repeat=6):
        A = [[0] * 4 for _ in range(4)]
        for (i, j), ch in zip(pairs, choices):
            if ch == 1:
                A[i][j] = 1
            elif ch == 2:
                A[j][i] = 1
        d_in = [sum(A[u][v] for u in range(4)) for v in range(4)]
        if min(d_in) >= 1:
            checked_delta1 += 1
            found = any(A[c][a] == 1 and d_in[c] == 1 and d_in[a] == 1 for c in range(4) for a in range(4))
            assert found, f"4-vertex Arc Lemma failed on {A}"
    print(f"  Theorem 3A (4-Vertex delta^- >= 1 Arc Lemma): 100% VERIFIED exhaustively ({checked_delta1}/729 graphs with delta^- >= 1)!")

    # 4B. CP-SAT sanity verification of Theorem 4B (5-reg |S_0|=3 and |S_0|=4 local exclusions, n=11..15)
    t_5r = 0.0
    for s_sz in (3, 4):
        for nv in (11, 12, 13, 14, 15):
            mod = cp_model.CpModel()
            M = [[mod.NewBoolVar(f"m_{i}_{j}") if i != j else None for j in range(nv)] for i in range(nv)]
            for i in range(nv):
                for j in range(i + 1, nv):
                    mod.Add(M[i][j] + M[j][i] <= 1)
                mod.Add(sum(M[i][j] for j in range(nv) if j != i) == 5)
                mod.Add(sum(M[j][i] for j in range(nv) if j != i) == 5)
            for x in range(1, nv):
                mod.Add(M[x][0] == (1 if x <= 5 else 0))
            for x in range(1, s_sz + 1):
                for u in range(5 + s_sz, nv):
                    mod.Add(M[u][x] == 0)
            for v in range(1, s_sz + 1):
                s = [mod.NewBoolVar(f"s_{v}_{x}") if x != v else None for x in range(nv)]
                t = [mod.NewBoolVar(f"t_{v}_{u}") if u != v else None for u in range(nv)]
                for x in range(nv):
                    if x != v:
                        mod.Add(s[x] <= M[x][v])
                        mod.Add(t[x] <= 1 - M[x][v])
                for u in range(nv):
                    if u == v:
                        continue
                    for x in range(nv):
                        if x == v or x == u:
                            continue
                        mod.Add(M[u][x] + s[x] - M[u][v] - t[u] <= 1)
                sum_s = sum(s[x] for x in range(nv) if x != v)
                sum_t = sum(t[u] for u in range(nv) if u != v)
                mod.Add(sum_s >= 3)
                mod.Add(sum_t <= sum_s - 1)
            sv = cp_model.CpSolver()
            sv.parameters.num_search_workers = 4
            assert sv.Solve(mod) == cp_model.INFEASIBLE
            t_5r += sv.WallTime()
    print(f"  Theorem 4B CP-SAT cross-check (5-reg |S_0|=3 & |S_0|=4 local exclusions, n=11..15): 10/10 INFEASIBLE [{t_5r:.2f}s]!")


# ============================================================================
# Section 5: Theorems 5 & 6 (2|E| High-Vertex, 10v QFree(5), 4-Reg PB(5)/CH(6))
# ============================================================================

def section5_theorems5_and_6():
    print("\n=== SECTION 5: THEOREMS 5 & 6 (2|E| HIGH-VERTEX, 10v QFree(5) LEMMA, & 4-REG PB(5)) ===")
    # 5A. Verify Theorem 5A (Universal 2|E| High-Vertex Theorem) via CP-SAT for (L, r) = (5,2), (6,3), (7,3), (7,4)
    def check_2r_bound(L, r):
        m = L + r
        mod = cp_model.CpModel()
        B = [[mod.NewBoolVar(f"b_{i}_{j}") if i != j else None for j in range(m)] for i in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                mod.Add(B[i][j] + B[j][i] <= 1)
        for i in range(L):
            for j in range(L):
                if i != j:
                    mod.Add(B[i][j] == (1 if j == (i + 1) % L else 0))
        # Enforce no cycle of length < L (for L <= 7) using path reachability P_t[i][j]
        P = [None, B]
        for t in range(2, L):
            Pt = [[mod.NewBoolVar(f"p{t}_{i}_{j}") if i != j else None for j in range(m)] for i in range(m)]
            for i in range(m):
                for j in range(m):
                    if i == j:
                        continue
                    for mid in range(m):
                        if mid != i and mid != j:
                            mod.Add(Pt[i][j] >= P[t - 1][i][mid] + B[mid][j] - 1)
            P.append(Pt)
        # No directed cycle of length 3..L-1
        for t in range(2, L - 1):
            for i in range(m):
                for j in range(m):
                    if i != j:
                        mod.Add(P[t][i][j] + B[j][i] <= 1)
        is_hi = [mod.NewBoolVar(f"hi_{i}") for i in range(m)]
        for i in range(m):
            d = sum(B[i][j] for j in range(m) if j != i)
            mod.Add(d >= 1)
            mod.Add(d >= 2 * is_hi[i])
        mod.Add(sum(is_hi) >= 2 * r + 1)
        sv = cp_model.CpSolver()
        sv.parameters.num_search_workers = 4
        assert sv.Solve(mod) == cp_model.INFEASIBLE
        return sv.WallTime()

    t_2r = 0.0
    for L, r in [(5, 2), (6, 2), (6, 3), (7, 3)]:
        t_2r += check_2r_bound(L, r)
    print(f"  Theorem 5A CP-SAT cross-check (#high >= 2r + 1 for (L,r) in (5,2),(6,2),(6,3),(7,3)): ALL INFEASIBLE [{t_2r:.2f}s]!")

    # 5B. Verify Theorem 6A's Sharp 10-Vertex QFree(5) Lemma (delta^+ >= 1 => |{v: d^+ >= 3}| <= 5)
    def check_10v_qfree5(L, q3):
        m = 10
        mod = cp_model.CpModel()
        B = [[mod.NewBoolVar(f"b_{i}_{j}") if i != j else None for j in range(m)] for i in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                mod.Add(B[i][j] + B[j][i] <= 1)
        for i in range(L):
            for j in range(L):
                if i != j:
                    mod.Add(B[i][j] == (1 if j == (i + 1) % L else 0))
        P2 = [[mod.NewBoolVar(f"p2_{i}_{k}") if i != k else None for k in range(m)] for i in range(m)]
        P3 = [[mod.NewBoolVar(f"p3_{i}_{l}") if i != l else None for l in range(m)] for i in range(m)]
        for i in range(m):
            for k in range(m):
                if i == k:
                    continue
                for j in range(m):
                    if j != i and j != k:
                        mod.Add(P2[i][k] >= B[i][j] + B[j][k] - 1)
                mod.Add(P2[i][k] + B[k][i] <= 1)
        for i in range(m):
            for k in range(i + 1, m):
                mod.Add(P2[i][k] + P2[k][i] <= 1)
        for i in range(m):
            for l in range(m):
                if i == l:
                    continue
                for k in range(m):
                    if k != i and k != l:
                        mod.Add(P3[i][l] >= P2[i][k] + B[k][l] - 1)
                mod.Add(P3[i][l] + P2[l][i] <= 1)
        if L >= 7:
            for i in range(m):
                for l in range(i + 1, m):
                    mod.Add(P3[i][l] + P3[l][i] <= 1)
        is3 = [mod.NewBoolVar(f"h3_{i}") for i in range(m)]
        for i in range(m):
            d = sum(B[i][j] for j in range(m) if j != i)
            mod.Add(d >= 1)
            mod.Add(d >= 3 * is3[i])
        mod.Add(sum(is3) >= q3)
        sv = cp_model.CpSolver()
        sv.parameters.num_search_workers = 4
        st = sv.Solve(mod)
        return st, sv.WallTime()

    for L, q3, expect_infeas in [(6, 6, True), (6, 5, False), (7, 5, True), (7, 4, False), (8, 4, True)]:
        st, wt = check_10v_qfree5(L, q3)
        if expect_infeas:
            assert st == cp_model.INFEASIBLE
            tag = "INFEASIBLE"
        else:
            assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE)
            tag = "SHARP FEASIBLE"
        print(f"  10v QFree(5) Lemma (L={L}, q3={q3}): {tag:14s} [{wt:.2f}s]")

    # 5C. Verify 4-regular QFree(5) PB(5) & 3-regular QFree(5) pointwise |B_5^+| >= 15 on test families
    # Check C_{25}^{1,2,3,4} (4-reg QFree(6)), C_{21}^{1,2,3,4} (4-reg QFree(5)), C_{16}^{1,2,3} (3-reg QFree(5)),
    # C_{19}^{1,2,3} (3-reg QFree(6)), and W43 §4 tiny(5,1,7,2) (7-reg QFree(5))!
    A_ti5, _ = w43_tiny(5, 1, 7, 2)
    for name, A, k, d in [
        ("C_16^{1,2,3} (3-reg QF5)", circulant(16, [1, 2, 3]), 5, 3),
        ("C_19^{1,2,3} (3-reg QF6)", circulant(19, [1, 2, 3]), 5, 3),
        ("C_21^{1,2,3,4} (4-reg QF5)", circulant(21, [1, 2, 3, 4]), 5, 4),
        ("C_25^{1,2,3,4} (4-reg QF6)", circulant(25, [1, 2, 3, 4]), 5, 4),
        ("W43 tiny(5,1,7,2) (7-reg QF5)", A_ti5, 5, 7),
    ]:
        ok, _ = check_qfree(A, k)
        assert ok
        bs_in, _ = balls_in(A, k)
        bs_out, _ = balls_in(transpose_A(A), k)
        assert max(bs_in) >= k * d and max(bs_out) >= k * d
        if d == 3:
            assert min(bs_in) >= 15 and min(bs_out) >= 15
        print(f"  PB({k}) check | {name:30s}: |B_{k}^+| in [{min(bs_out)},{max(bs_out)}], |B_{k}^-| in [{min(bs_in)},{max(bs_in)}] >= {k*d}")


def main():
    t0 = time.time()
    section1_stage1_census()
    section2_layer_cake_and_matrix_audit()
    section3_theorem2_and_d10()
    section4_theorems3_and_4()
    section5_theorems5_and_6()
    print(f"\nALL VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS) in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
