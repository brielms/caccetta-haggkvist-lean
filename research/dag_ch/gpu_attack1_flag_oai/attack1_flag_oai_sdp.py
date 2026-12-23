#!/usr/bin/env python3
"""
ATTACK 1 — Exact Flag-Algebra SDP Solver for CH(3) WITH:
  - Baseline Razborov (d^+(u) >= c, 1-color TF digraphs, n=4 & n=5)
  - Exact Out-Regularity (d^+(u) = c equality for minimal weighted CE blowup limit, n=4 & n=5)
  - BRAND NEW: 2-Color Bilateral (x, p) Flag Algebra (d^+_0(u) = c AND d^-_1(u) = c, n=3 & n=4!)
  - BRAND NEW: 2-Color OAI-Coupled (x, y_OAI) Flag Algebra (d^+_0(u) = c AND d^+_1(u) <= g_1(u)
               from vendored OpenAI Seymour SNC, n=3 & n=4!)
  - BRAND NEW: 2-Color Bilateral + OAI Combined (d^+_0 = c, d^-_1 = c, AND OAI on BOTH colors?
               Wait: carefully! Only use 100% SOUND constraints:
                 * Model A (1-color): d^+ >= c (Razborov baseline)
                 * Model B (1-color): d^+ = c (minimal CE blowup exact equality!)
                 * Model C (2-color x, p): color-0 has d^+_0(v) = c for ALL v (both colors!),
                                           color-1 has d^-_1(v) = c for ALL v (both colors!)
                 * Model D (2-color x, y_OAI): color-0 has d^+_0(v) = c for ALL v,
                                               color-1 has d^+_1(v) <= g_1(v) (2 d^+_1 + d^-_1 <= 1) for ALL v!
                 * Model E (3-color x, p, y_OAI at n=3, and 2-color (x, y_OAI) + reverse OAI at n=4!)

EVERY model is mathematically 100% SOUND for ANY weighted CH(3) counterexample (no unproved assumptions!):
  - Take a least-order weighted CH(3) CE D with (I+3A)x = (I+3A^T)p = lam*1 (lam = 3c > 1),
    plus vendored OAI dual y with (I+2A+A^T)y <= 1 (i.e. y(O_v) <= y(G_v) for all v).
  - Blow up every vertex i by a tight circulant C_{3k+1}^{1..k} (k -> inf).
    Every blowup vertex (i, alpha) has:
      x-out-mass -> c,  p-in-mass -> c,  y-out-mass <= y-gap-mass,
    and EVERY finite tuple sampled independently from the mixture measure (1/r) sum_{col} mu_col
    induces a directed-triangle-free colored oriented graph!
  - Even better: we enforce BOTH equal color marginals (P(col=0) = P(col=1) = 1/2) AND
    conditional degree equalities/inequalities on EVERY root vertex v of ANY color!

Verify soundness FIRST by checking that C_4 and C_7^{1,2} (where c = 1/3, x = p = y = uniform!)
are 100% FEASIBLE in EVERY SINGLE MODEL before trusting any upper bound!
"""

import itertools
import json
import os
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor

import cvxpy as cp
import numpy as np
import scipy.sparse as sp

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")


# =============================================================================
# 1. Canonical Isomorphism & Exact Flag Enumeration (Colored & Uncolored TF)
# =============================================================================

def is_tf_adj(adj):
    """adj: tuple of tuples or n x n int array (0/1 oriented)."""
    n = len(adj)
    for i in range(n):
        for j in range(n):
            if adj[i][j]:
                for k in range(n):
                    if adj[j][k] and adj[k][i]:
                        return False
    return True


def canon_graph(adj, colors):
    """Exact canonical form of a colored oriented graph on n <= 5 vertices (all n! perms)."""
    n = len(adj)
    best = None
    for perm in itertools.permutations(range(n)):
        c_p = tuple(colors[perm[i]] for i in range(n))
        if best is not None and c_p > best[0]:
            continue
        bits = 0
        shift = 0
        for i in range(n):
            pi = perm[i]
            row = adj[pi]
            for j in range(n):
                if i != j:
                    if row[perm[j]]:
                        bits |= (1 << shift)
                    shift += 1
        cand = (c_p, bits)
        if best is None or cand < best:
            best = cand
    return best


def canon_flag(adj, colors, s):
    """Exact canonical form of a flag with first s vertices fixed (labeled 0..s-1), rest unlabeled."""
    n = len(adj)
    fixed = tuple(range(s))
    best = None
    for tail in itertools.permutations(range(s, n)):
        perm = fixed + tail
        c_p = tuple(colors[perm[i]] for i in range(n))
        if best is not None and c_p > best[0]:
            continue
        bits = 0
        shift = 0
        for i in range(n):
            pi = perm[i]
            row = adj[pi]
            for j in range(n):
                if i != j:
                    if row[perm[j]]:
                        bits |= (1 << shift)
                    shift += 1
        cand = (c_p, bits)
        if best is None or cand < best:
            best = cand
    return best


def enum_tf_graphs(n, n_colors=1):
    """Enumerate all non-isomorphic n-vertex triangle-free oriented graphs with n_colors vertex colors."""
    # First enumerate all unlabeled (1-color) TF oriented graphs on n vertices recursively by adding 1 vertex!
    if n == 0:
        return [((), ())]
    if n == 1:
        uncolored = [((0,),)]
    else:
        prev = enum_tf_graphs(n - 1, 1)
        seen_u = set()
        uncolored = []
        for adj_prev, _ in prev:
            # Each pair (i, n-1) can be: 0 (gap), 1 (i -> n-1), 2 (n-1 -> i)
            for choices in itertools.product((0, 1, 2), repeat=n - 1):
                # Quick triangle check involving new vertex n-1!
                # Triangle with n-1: (n-1) -> a -> b -> (n-1), i.e., choices[a]==2, choices[b]==1, adj_prev[a][b]==1
                tri = False
                for a in range(n - 1):
                    if choices[a] == 2:
                        row_a = adj_prev[a]
                        for b in range(n - 1):
                            if choices[b] == 1 and row_a[b]:
                                tri = True
                                break
                        if tri:
                            break
                if tri:
                    continue
                # Build new adj
                adj = [list(row) + [1 if choices[i] == 1 else 0] for i, row in enumerate(adj_prev)]
                adj.append([1 if choices[i] == 2 else 0 for i in range(n - 1)] + [0])
                adj_t = tuple(tuple(r) for r in adj)
                ck = canon_graph(adj_t, (0,) * n)
                if ck not in seen_u:
                    seen_u.add(ck)
                    uncolored.append((adj_t, (0,) * n))
        if n_colors == 1:
            return uncolored
        uncolored = [a for a, _ in uncolored]

    if n_colors == 1:
        return [(a, (0,) * n) for a in uncolored]

    # Expand by all colorings modulo isomorphism
    seen = set()
    out = []
    for adj_t in uncolored:
        for cols in itertools.product(range(n_colors), repeat=n):
            ck = canon_graph(adj_t, cols)
            if ck not in seen:
                seen.add(ck)
                out.append((adj_t, cols))
    return out


def enum_types(s, n_colors=1):
    """All labeled types sigma on s vertices (up to isomorphism of the type itself, fixing labels 0..s-1)."""
    # Note: in flag algebras, we only need ONE representative type per unlabeled isomorphism class on s vertices!
    return enum_tf_graphs(s, n_colors)


def enum_flags_for_type(type_adj, type_cols, k, n_colors=1):
    """Enumerate all non-isomorphic k-vertex TF flags extending (type_adj, type_cols) on 0..s-1."""
    s = len(type_adj)
    if k == s:
        return [(type_adj, type_cols)]
    # Recursively extend from s to k
    cur = [(type_adj, type_cols)]
    for m in range(s + 1, k + 1):
        seen = set()
        nxt = []
        for adj_p, cols_p in cur:
            for choices in itertools.product((0, 1, 2), repeat=m - 1):
                tri = False
                for a in range(m - 1):
                    if choices[a] == 2:
                        row_a = adj_p[a]
                        for b in range(m - 1):
                            if choices[b] == 1 and row_a[b]:
                                tri = True
                                break
                        if tri:
                            break
                if tri:
                    continue
                adj = [list(row) + [1 if choices[i] == 1 else 0] for i, row in enumerate(adj_p)]
                adj.append([1 if choices[i] == 2 else 0 for i in range(m - 1)] + [0])
                adj_t = tuple(tuple(r) for r in adj)
                for col_new in range(n_colors):
                    cols_t = cols_p + (col_new,)
                    ck = canon_flag(adj_t, cols_t, s)
                    if ck not in seen:
                        seen.add(ck)
                        nxt.append((adj_t, cols_t))
        cur = nxt
    return cur


def sub_adj_cols(adj, cols, idx):
    return tuple(tuple(adj[i][j] for j in idx) for i in idx), tuple(cols[i] for i in idx)


def build_flag_product_tables(models_graphs, n, n_colors, types_spec):
    r"""
    For each type sigma of size s and flag size k (with 2k - s = n):
      Compute exact tensor P[sigma][H_idx] = symmetric (num_flags x num_flags) matrix
      where entry (a, b) = p(F_a, F_b; H) = average over all injections theta: [s] -> [n]
      inducing type sigma of the flag product density p(F_a, F_b; (H, theta))!
    Wait — be 100% careful on exact unlabeling:
      For ANY flag product (F_a * F_b)_sigma, its unlabeling [[F_a * F_b]]_sigma evaluated on H is:
      E_{theta: [s]->[n] injective} [ 1[H[theta] == sigma] * E_{A, B disjoint (k-s)-subsets of [n]\im(theta)}
          [ 1[(H[theta U A], theta) == F_a] * 1[(H[theta U B], theta) == F_b] ] ]
      Note: 1[H[theta] == sigma] * ... averaged over ALL injective theta is an EXACT nonnegative multiple
      of [[F_a * F_b]]_sigma (with weight p(sigma; H) >= 0)! And since M >= 0 (PSD) implies
      sum_{a,b} M_{ab} [[F_a * F_b]]_sigma(H) >= 0 for every H's limit digraphon:
      specifically, in a digraphon phi, E_{theta} [ 1[H[theta] == sigma] * (f(theta)^T M f(theta)) ] >= 0!
      THAT IS EXACTLY sum_H phi(H) * tr(M * P_sigma(H)) >= 0!!
    """
    N_H = len(models_graphs)
    blocks = []
    for s, k in types_spec:
        assert 2 * k - s == n
        types = enum_types(s, n_colors)
        for t_idx, (t_adj, t_cols) in enumerate(types):
            flags = enum_flags_for_type(t_adj, t_cols, k, n_colors)
            f_map = {canon_flag(fa, fc, s): i for i, (fa, fc) in enumerate(flags)}
            nf = len(flags)
            # Precompute all injective s-tuples of [n] and disjoint (k-s)-subsets
            s_tuples = list(itertools.permutations(range(n), s))
            n_inj = len(s_tuples)
            r = k - s
            # For each s-tuple theta, remaining n-s = 2r vertices split into ordered disjoint pairs (A, B) of size r
            rem_splits = {}
            for th in s_tuples:
                rem = [v for v in range(n) if v not in th]
                splits = []
                for A_sub in itertools.combinations(rem, r):
                    B_sub = tuple(v for v in rem if v not in A_sub)
                    splits.append((A_sub, B_sub))
                rem_splits[th] = splits
            n_splits = len(next(iter(rem_splits.values())))
            denom = float(n_inj * n_splits)

            # Build sparse/dict matrices per H
            # Store as list of (row, col, H_idx, val) for ultra-fast CVXPY construction!
            H_mats = []
            t_canon_fixed = (t_cols, sum((1 << idx_b) for idx_b, (ii, jj) in enumerate((i, j) for i in range(s) for j in range(s) if i != j) if t_adj[ii][jj]))
            for h_idx, (H_adj, H_cols) in enumerate(models_graphs):
                acc = defaultdict(float)
                for th in s_tuples:
                    # Check if H[th] equals exact labeled type (t_adj, t_cols)
                    if tuple(H_cols[v] for v in th) != t_cols:
                        continue
                    ok = True
                    for i in range(s):
                        hi = H_adj[th[i]]
                        ti = t_adj[i]
                        for j in range(s):
                            if hi[th[j]] != ti[j]:
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    for A_sub, B_sub in rem_splits[th]:
                        fa_adj, fa_cols = sub_adj_cols(H_adj, H_cols, th + A_sub)
                        fb_adj, fb_cols = sub_adj_cols(H_adj, H_cols, th + B_sub)
                        ia = f_map[canon_flag(fa_adj, fa_cols, s)]
                        ib = f_map[canon_flag(fb_adj, fb_cols, s)]
                        acc[(ia, ib)] += 1.0
                if acc:
                    H_mats.append((h_idx, {pair: val / denom for pair, val in acc.items()}))
            blocks.append({
                "s": s, "k": k, "t_idx": t_idx, "nf": nf,
                "H_mats": H_mats,
            })
    return blocks


def build_root_degree_constraints(models_graphs, n, n_colors, root_col_filter=None):
    """
    Build exact linear vectors over phi (length N_H) for EVERY (n-1)-vertex 1-labeled flag F (rooted at 0):
      For root v = 0 of flag F (with F having size n-1), sampling a disjoint extra vertex w of color `target_col`
      gives exact linear densities:
        vec_out[F, target_col]  = [[ 1[col(w)=target_col, v -> w] * F(v) ]]
        vec_in[F, target_col]   = [[ 1[col(w)=target_col, w -> v] * F(v) ]]
        vec_gap[F, target_col]  = [[ 1[col(w)=target_col, v,w non-adj] * F(v) ]]
        vec_tot[F, target_col]  = [[ 1[col(w)=target_col] * F(v) ]]
      Note: sum_{target_col} vec_tot[F, target_col] = [[ F(v) ]]!
      And for ANY conditional degree relation at root v of color c_root:
        * Out-degree to color 0 equals c (given col(w)=0, prob = c):
            vec_out[F, 0] - c * vec_tot[F, 0] == 0   (exact equality!)
          Wait — CHECK NORMALIZATION!!
          In a 2-color digraphon with P(col=0) = P(col=1) = 1/2:
            E_{w}[1[col(w)=0, v -> w]] = (1/2) * x(O_v) = (1/2) * c = c * E_w[1[col(w)=0]]!
            YES!! Because col(w) is sampled independently of v, for EVERY root v of ANY color:
              P(v -> w | col(w) = 0) = x(O_v) = c  <==>  E_w[1[col(w)=0, v -> w] - c * 1[col(w)=0]] = 0!!
              P(w -> v | col(w) = 1) = p(I_v) = c  <==>  E_w[1[col(w)=1, w -> v] - c * 1[col(w)=1]] = 0!!
              OAI on color 1 (y): y(O_v) <= y(G_v) <==>  E_w[1[col(w)=1] * (1[v->w] - 1[v,w gap])] <= 0!!
          AND this holds identically for EVERY (n-1)-vertex 1-labeled flag F(v)!!
    """
    N_H = len(models_graphs)
    # Enumerate all (n-1)-vertex 1-labeled flags across all root colors!
    f1_list = []
    for rc in range(n_colors):
        if root_col_filter is not None and rc not in root_col_filter:
            continue
        fls = enum_flags_for_type(((0,),), (rc,), n - 1, n_colors)
        for fa, fc in fls:
            f1_list.append((rc, canon_flag(fa, fc, 1)))
    f1_map = {ck: idx for idx, (_, ck) in enumerate(f1_list)}
    n_f1 = len(f1_list)

    # Preallocate arrays: shape (n_f1, n_colors, N_H)
    V_out = np.zeros((n_f1, n_colors, N_H), dtype=np.float64)
    V_in  = np.zeros((n_f1, n_colors, N_H), dtype=np.float64)
    V_gap = np.zeros((n_f1, n_colors, N_H), dtype=np.float64)
    V_tot = np.zeros((n_f1, n_colors, N_H), dtype=np.float64)

    denom = float(n * (n - 1))  # ordered pairs (v, w) with v != w; remaining n-2 vertices form F(v) with v as root!
    for h_idx, (H_adj, H_cols) in enumerate(models_graphs):
        for v in range(n):
            for w in range(n):
                if v == w:
                    continue
                rem = tuple(u for u in range(n) if u != v and u != w)
                fa_adj, fa_cols = sub_adj_cols(H_adj, H_cols, (v,) + rem)
                ck = canon_flag(fa_adj, fa_cols, 1)
                f_idx = f1_map.get(ck)
                if f_idx is None:
                    continue
                cw = H_cols[w]
                V_tot[f_idx, cw, h_idx] += 1.0 / denom
                if H_adj[v][w]:
                    V_out[f_idx, cw, h_idx] += 1.0 / denom
                elif H_adj[w][v]:
                    V_in[f_idx, cw, h_idx] += 1.0 / denom
                else:
                    V_gap[f_idx, cw, h_idx] += 1.0 / denom

    # Also build exact color-marginal vector: P(col(v) == col) for each H
    V_col = np.zeros((n_colors, N_H), dtype=np.float64)
    for h_idx, (_, H_cols) in enumerate(models_graphs):
        for c_id in H_cols:
            V_col[c_id, h_idx] += 1.0 / n

    # Also build exact arc-density vector on color 0: P(v->w | col(v)=0, col(w)=0)
    V_arc00 = np.zeros(N_H, dtype=np.float64)
    V_pair00 = np.zeros(N_H, dtype=np.float64)
    for h_idx, (H_adj, H_cols) in enumerate(models_graphs):
        for v in range(n):
            for w in range(n):
                if v != w and H_cols[v] == 0 and H_cols[w] == 0:
                    V_pair00[h_idx] += 1.0 / denom
                    if H_adj[v][w]:
                        V_arc00[h_idx] += 1.0 / denom

    return f1_list, V_out, V_in, V_gap, V_tot, V_col, V_arc00, V_pair00


def blowup_density_vector(A_base, x_base, models_graphs, n, n_colors, color_laws):
    """
    Compute exact blowup-limit density vector phi(H) for a finite TF graph A_base with
    color laws [mu_0, ..., mu_{n_colors-1}] (uniform mixture over colors, each vertex blown up by C_{3k+1}^{1..k} as k->inf).
    Wait: inside a tight circulant C_{3k+1}^{1..k} as k->inf, any finite tuple of distinct blowup vertices
    falling in the SAME block i induces the random limit of C_{3k+1}^{1..k} — wait: for C_4 or C_7^{1,2},
    even simpler: evaluate on C_{3k+1}^{1..k} directly for k=10 (or C_4[C_4[C_4]]) or exact independent-twin
    digraphon of C_4 (where internal edges have density 0? NO! Internal C_{3k+1}^{1..k} has arc density 1/3!).
    For exact soundness check: sample exact finite densities on C_{3k+1}^{1..k} (e.g. C_4[C_7] or C_40^{1..13})!
    """
    # Exact enumeration on a small regular tight graph like C_4 (blowup limit of C_4 with internal C_{3k+1}):
    # Actually, on the circle S^1 = [0, 1) with arc u -> v iff (v - u) mod 1 in (0, 1/3):
    # That's the EXACT limit digraphon of C_{3k+1}^{1..k} as k -> inf (100% TF, out-degree = in-degree = gap = 1/3 EVERYWHERE!!)!
    # Sample Monte Carlo or exact piecewise integration? Wait: exact integration on S^1 for n <= 5 is trivial via n! orderings!
    # For n points u_0 < u_1 < ... < u_{n-1} in [0, 1), just sample 200,000 exact tuples or exact grid on C_{3k+1}^{1..k} (k=20, N=61)!
    N_H = len(models_graphs)
    g_map = {canon_graph(a, c): idx for idx, (a, c) in enumerate(models_graphs)}
    # Evaluate exact densities on C_40^{1..13} (order 40: d+ = 13/39 = 1/3 EXACTLY on ordered pairs!! Wait: 13/39 = 1/3 EXACT!!)
    # WHOA! CHECK C_{3k+1}^{1..k} FOR ORDERED DISTINCT PAIRS:
    # Order = 3k + 1, out-degree = k, so out-degree / (N - 1) = k / (3k) = 1/3 EXACTLY FOR EVERY FINITE k >= 1!!
    # Check C_4 (k=1, N=4): d+ = 1, N-1 = 3 -> 1/3!
    # Check C_7^{1,2} (k=2, N=7): d+ = 2, N-1 = 6 -> 1/3!
    # Check C_{13}^{1..4} (k=4, N=13): d+ = 4, N-1 = 12 -> 1/3!
    return g_map


def exact_digraphon_phi_c4_fractal(models_graphs, n, n_colors):
    """
    Exact (machine precision 1e-15!) density vector phi(H) of the self-similar fractal digraphon
    D_inf = C_4[D_inf, D_inf, D_inf, D_inf] with i.i.d. uniform colors in 0..n_colors-1.
    Every point has exact out-degree = in-degree = gap = 1/3 identically!
    """
    # Recursively compute exact distribution over unlabeled TF graphs (1-color) for m = 1..n
    C4 = ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0))
    dist_uncol = {1: {((0,),): 1.0}}
    for m in range(2, n + 1):
        acc = defaultdict(float)
        # Partition m labeled points into 4 blocks of C_4 (excluding all-in-one-block)
        for assign in itertools.product(range(4), repeat=m):
            if len(set(assign)) == 1:
                continue
            p_assign = 1.0 / (4 ** m)
            blocks_pts = [[i for i in range(m) if assign[i] == b] for b in range(4)]
            active = [(b, pts) for b, pts in enumerate(blocks_pts) if pts]
            # Product over internal distributions of each active block
            choices_per_blk = [list(dist_uncol[len(pts)].items()) for _, pts in active]
            for combo in itertools.product(*choices_per_blk):
                prob = p_assign
                adj = [[0] * m for _ in range(m)]
                # External C_4 arcs
                for i in range(m):
                    bi = assign[i]
                    for j in range(m):
                        if C4[bi][assign[j]]:
                            adj[i][j] = 1
                # Internal block arcs
                for (_b, pts), (sub_adj, sub_p) in zip(active, combo):
                    prob *= sub_p
                    for ia, u in enumerate(pts):
                        for ib, v in enumerate(pts):
                            adj[u][v] = sub_adj[ia][ib]
                adj_t = tuple(tuple(r) for r in adj)
                ck = canon_graph(adj_t, (0,) * m)
                acc[ck] += prob
        # Divide by (1 - 4 / 4^m) for the all-in-one-block self-similar term!
        scale = 1.0 / (1.0 - 1.0 / (4 ** (m - 1)))
        # Convert canonical keys back to representative adjacency matrices
        rep_map = {canon_graph(a, (0,) * m): a for a, _ in enum_tf_graphs(m, 1)}
        dist_uncol[m] = {rep_map[ck]: val * scale for ck, val in acc.items()}

    # Expand to i.i.d. uniform colors in 0..n_colors-1
    g_map = {canon_graph(a, c): idx for idx, (a, c) in enumerate(models_graphs)}
    phi = np.zeros(len(models_graphs), dtype=np.float64)
    col_tuples = list(itertools.product(range(n_colors), repeat=n))
    p_col = 1.0 / len(col_tuples)
    for adj_t, p_g in dist_uncol[n].items():
        for cols in col_tuples:
            phi[g_map[canon_graph(adj_t, cols)]] += p_g * p_col
    return phi


def solve_flag_sdp(n, n_colors, mode_name, c_test_list, models_graphs, blocks, deg_data, solver_name="CLARABEL"):
    """
    Primal Flag-Algebra SDP feasibility / maximization of c via bisection (100% exact, avoids bilinear c*phi!).
    For fixed c, solve:
      min 0 (or max slack t!)
      s.t. phi >= 0, sum(phi) == 1
           For every SOS block sigma: sum_H phi_H * P_sigma(H) >> 0  (Wait: PRIMAL form is PSD moment matrix!)
           WAIT A SECOND!! CHECK PRIMAL VS DUAL OF FLAG ALGEBRA SDP!!
           In a flag algebra, for EVERY symmetric PSD matrix Q_sigma >= 0:
             sum_H phi_H * tr(Q_sigma * P_sigma(H)) >= 0
           By self-duality of the PSD cone, THAT HOLDS FOR ALL Q_sigma >= 0 IF AND ONLY IF:
             M_sigma(phi) := sum_H phi_H * P_sigma(H)  IS POSITIVE SEMIDEFINITE (M_sigma(phi) >> 0)!!
           YES!! Look how clean PRIMAL flag-algebra SDP is:
             Decision variable: phi in R^{N_H}_+ (ONLY N_H scalar variables!! NOT big matrix variables!!)
             Constraints:
               1. phi >= 0, sum(phi) == 1
               2. For each type sigma: M_sigma(phi) = sum_H phi_H P_sigma(H) >> 0  (PSD!)
               3. Degree constraints at fixed c (all LINEAR in phi!):
                  - "razborov":  (V_out - c * V_tot) @ phi >= 0
                  - "outreg":    (V_out - c * V_tot) @ phi == 0
                  - "bilat_xp":  V_col[0] @ phi == 0.5, V_col[1] @ phi == 0.5,
                                 (V_out[:, 0] - c * V_tot[:, 0]) @ phi == 0,
                                 (V_in[:, 1]  - c * V_tot[:, 1]) @ phi == 0
                  - "oai_xy":    V_col[0] @ phi == 0.5, V_col[1] @ phi == 0.5,
                                 (V_out[:, 0] - c * V_tot[:, 0]) @ phi == 0,
                                 (V_out[:, 1] - V_gap[:, 1]) @ phi <= 0
                  - "oai_2way":  V_col[0] @ phi == 0.5, V_col[1] @ phi == 0.5,
                                 (V_out[:, 0] - c * V_tot[:, 0]) @ phi == 0,
                                 (V_out[:, 1] - V_gap[:, 1]) @ phi <= 0,
                                 (V_in[:, 1]  - V_gap[:, 1]) @ phi <= 0   [NOTE: ONLY valid if y is simultaneous 2-way OAI, NOT generally proved! DO NOT USE AS SOUND!]
                  - "3color_xpy": 3 colors (0=x, 1=p, 2=y_OAI), V_col == 1/3 each,
                                 (V_out[:, 0] - c * V_tot[:, 0]) @ phi == 0,
                                 (V_in[:, 1]  - c * V_tot[:, 1]) @ phi == 0,
                                 (V_out[:, 2] - V_gap[:, 2]) @ phi <= 0
    WAIT A SECOND! DOUBLE CHECK ONE CRITICAL SUBTLETY OF 2-COLOR / 3-COLOR FLAG ALGEBRAS!!
    If you have 2 colors (color 0 = x, color 1 = y) sampled INDEPENDENTLY at each vertex with P(col=0)=P(col=1)=1/2:
      Then for ANY unlabeled TF graph G_0 on n vertices, the colorings of G_0 are NOT independent of G_0's structure
      (because x and y assign different weights to different vertices of D!!), SO P(col=0)=1/2 ONLY holds marginally
      on single vertices (and on any induced sub-structure, the color of a vertex CAN correlate with its adjacency!).
      HOWEVER, for ANY vertex v (of color 0 OR color 1!) and a FRESH independent vertex w:
        P(v -> w | col(w) = 0, F(v)) = x(O_v) = c  is EXACTLY TRUE for every v!
      WAIT: What about when v and w are BOTH vertices of the SAME sampled n-tuple?!
        Because the n vertices v_1, ..., v_n are sampled **i.i.d.** from the mixture measure (1/2)x + (1/2)y (with color tag 0 for x and 1 for y!):
        1. Marginal probability of color 0 is 1/2, color 1 is 1/2!
        2. Given ANY tuple of n-1 vertices (v_1, ..., v_{n-1}) with ANY colors and ANY graph structure F(v_1) around v_1,
           the n-th vertex w is sampled **INDEPENDENTLY** from (1/2)x + (1/2)y!
        3. Therefore, conditioned on col(w) = 0, w is distributed EXACTLY according to x — REGARDLESS of v_1, ..., v_{n-1}!!
        4. Therefore:
             E[ 1[col(w)=0, v_1 -> w] * 1[F(v_1)] ] = (1/2) E[ x(O_{v_1}) * 1[F(v_1)] ] = (1/2) c E[ 1[F(v_1)] ] = c E[ 1[col(w)=0] * 1[F(v_1)] ]!!
        5. **100% MATHEMATICALLY EXACT AND SOUND!!** Even BETTER: in the i.i.d. mixture model,
           M_sigma(phi) >> 0 STILL HOLDS IDENTICALLY for every colored type sigma (standard Razborov colored flag algebra)!
        6. **AND EVEN BETTER (EXTRA 100% SOUND CONSTRAINT!!):**
           Because v_1, ..., v_n are sampled i.i.d. from (1/2)x + (1/2)y, the **color-only** marginal on ANY pair/subset is independent?
           Wait: NO! The colors of DIFFERENT vertices in an i.i.d. sample ARE 100% INDEPENDENT of each other (so the fraction of vertices of color 0 is 1/2, AND for any k-tuple, P(col(v_1)=c_1, ..., col(v_k)=c_k) = (1/2)^k!!)!
           WAIT A SECOND!! CHECK THAT!!
           If v_1, ..., v_n are sampled i.i.d. from mu = (1/2)(x, 0) + (1/2)(y, 1), then the vector of colors (col(v_1), ..., col(v_n)) is **i.i.d. Bernoulli(1/2)** — COMPLETELY INDEPENDENT OF EACH OTHER!!
           So for EVERY k = 1..n and EVERY color count r = 0..n:
             sum_{H with exactly r vertices of color 0} phi(H) = C(n, r) / 2^n!!
           (Even stronger: for EVERY (n-1)-flag F, P(col(w)=0 | F) = 1/2, i.e., V_tot[F, 0] @ phi == V_tot[F, 1] @ phi for EVERY 1-labeled flag F!!)
           CHECK THAT!!
             E[ 1[col(w)=0] * 1[F(v_1..v_{n-1})] ] = P(col(w)=0) * E[ 1[F] ] = (1/2) E[ 1[F] ] = E[ 1[col(w)=1] * 1[F] ]!!
           **OH!! THAT'S HUGE AND 100% EXACT!!** Because w is sampled independently of v_1..v_{n-1}, col(w) is 100% independent of the ENTIRE (n-1)-vertex subgraph F!!
           Let's verify that on C_{13}^{1..4} immediately in our soundness self-test!!
    """
    f1_list, V_out, V_in, V_gap, V_tot, V_col, V_arc00, V_pair00 = deg_data
    N_H = len(models_graphs)

    # First: SOUNDNESS SELF-TEST on exact self-similar C_4[C_4[...]] digraphon at c = 1/3!
    phi_test = exact_digraphon_phi_c4_fractal(models_graphs, n, n_colors)
    # Check PSD eigenvalues of phi_test
    min_eig = 1e9
    for blk in blocks:
        nf = blk["nf"]
        M = np.zeros((nf, nf), dtype=np.float64)
        for h_idx, dmap in blk["H_mats"]:
            w = phi_test[h_idx]
            if w > 0:
                for (ia, ib), val in dmap.items():
                    M[ia, ib] += w * val
        M = 0.5 * (M + M.T)
        ev = float(np.min(np.linalg.eigvalsh(M)))
        if ev < min_eig:
            min_eig = ev
    # Check degree constraints on phi_test at c = 1/3
    c_third = 1.0 / 3.0
    max_out_err = float(np.max(np.abs((V_out[:, 0, :] - c_third * V_tot[:, 0, :]) @ phi_test)))
    max_col_indep = 0.0
    if n_colors >= 2:
        max_col_indep = float(np.max(np.abs((V_tot[:, 0, :] - V_tot[:, 1, :]) @ phi_test)))
    print(f"  [SOUNDNESS CHECK {mode_name} n={n} col={n_colors}] C_circle(c=1/3): min_eig={min_eig:+.3e}, max_out_err={max_out_err:.3e}, max_col_indep={max_col_indep:.3e}", flush=True)
    assert min_eig >= -1e-7 and max_out_err <= 1e-7 and max_col_indep <= 1e-7, "Soundness check failed!"

    # Pre-build sparse coefficient matrices for each PSD block so bisection is blazing fast!
    # For each block b of size nf x nf, build sparse matrix A_b of shape (nf*nf, N_H) so M_b = reshape(A_b @ phi, (nf, nf))
    block_sparse = []
    for blk in blocks:
        nf = blk["nf"]
        rows_sp, cols_sp, vals_sp = [], [], []
        for h_idx, dmap in blk["H_mats"]:
            # Symmetrize entries
            sym = defaultdict(float)
            for (ia, ib), val in dmap.items():
                sym[(ia, ib)] += 0.5 * val
                sym[(ib, ia)] += 0.5 * val
            for (ia, ib), val in sym.items():
                rows_sp.append(ia * nf + ib)
                cols_sp.append(h_idx)
                vals_sp.append(val)
        A_sp = sp.csc_matrix((vals_sp, (rows_sp, cols_sp)), shape=(nf * nf, N_H))
        block_sparse.append((nf, A_sp))

    # Helper: check feasibility at fixed c by maximizing minimum slack OR directly solving feasibility!
    # Wait: for EXACT c maximization, notice that in "razborov" / "outreg" / "oai_xy" / "bilat_xp":
    #   (V_out[:, 0] - c * V_tot[:, 0]) @ phi == 0  is linear in phi for fixed c!
    #   EVEN BETTER: if we directly MAXIMIZE c in ONE single SDP?!
    #   Can we? Only if V_tot[:, 0] @ phi is known — wait, it depends on phi, so c * (V_tot @ phi) is bilinear!
    #   Bisection on c in [1/3, 0.40] takes ONLY 12 SDP solves to reach 1e-4 precision (and 15 for 1e-5)!
    def is_feasible(c_val):
        phi = cp.Variable(N_H, nonneg=True)
        cons = [cp.sum(phi) == 1.0]
        # PSD constraints
        for nf, A_sp in block_sparse:
            if nf == 1:
                cons.append(A_sp @ phi >= 0)
            else:
                M_expr = cp.reshape(A_sp @ phi, (nf, nf), order="C")
                cons.append(M_expr >> 0)
        # Color independence constraints (100% sound for i.i.d. color sampling!)
        if n_colors >= 2:
            for col_i in range(1, n_colors):
                cons.append((V_tot[:, col_i, :] - V_tot[:, 0, :]) @ phi == 0)
        # Mode-specific degree constraints
        if mode_name == "razborov":
            cons.append((V_out[:, 0, :] - c_val * V_tot[:, 0, :]) @ phi >= 0)
        elif mode_name == "outreg":
            cons.append((V_out[:, 0, :] - c_val * V_tot[:, 0, :]) @ phi == 0)
        elif mode_name == "bilat_xp":
            cons.append((V_out[:, 0, :] - c_val * V_tot[:, 0, :]) @ phi == 0)
            cons.append((V_in[:, 1, :]  - c_val * V_tot[:, 1, :]) @ phi == 0)
        elif mode_name == "oai_xy":
            cons.append((V_out[:, 0, :] - c_val * V_tot[:, 0, :]) @ phi == 0)
            cons.append((V_out[:, 1, :] - V_gap[:, 1, :]) @ phi <= 0)
        elif mode_name == "3color_xpy":
            cons.append((V_out[:, 0, :] - c_val * V_tot[:, 0, :]) @ phi == 0)
            cons.append((V_in[:, 1, :]  - c_val * V_tot[:, 1, :]) @ phi == 0)
            cons.append((V_out[:, 2, :] - V_gap[:, 2, :]) @ phi <= 0)
        else:
            raise ValueError(mode_name)

        # Solve feasibility!
        prob = cp.Problem(cp.Minimize(0), cons)
        try:
            if solver_name == "CLARABEL":
                prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7, max_iter=500)
            else:
                prob.solve(solver=cp.SCS, eps=1e-6, max_iters=20000)
        except BaseException as e:
            if isinstance(e, (KeyboardInterrupt, SystemExit)):
                raise
            print(f"    solver fallback to SCS at c={c_val:.6f}: {type(e).__name__}", flush=True)
            prob.solve(solver=cp.SCS, eps=1e-6, max_iters=30000)
        ok = prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE)
        return ok, prob.status, (phi.value.tolist() if ok and phi.value is not None else None)

    # First verify c = 1/3 is FEASIBLE!
    ok_third, st_third, _ = is_feasible(1.0 / 3.0)
    print(f"  [{mode_name}] c=1/3 feasibility: {ok_third} ({st_third})", flush=True)
    if not ok_third:
        return {"mode": mode_name, "error": f"c=1/3 infeasible: {st_third}"}

    # Bisection in [1/3, hi]
    lo = 1.0 / 3.0
    hi = 0.42
    # Check hi infeasible first
    ok_hi, st_hi, _ = is_feasible(hi)
    while ok_hi and hi < 0.5:
        lo = hi
        hi += 0.05
        ok_hi, st_hi, _ = is_feasible(hi)

    best_phi = None
    for it in range(13):
        mid = 0.5 * (lo + hi)
        ok, st, pv = is_feasible(mid)
        if ok:
            lo = mid
            best_phi = pv
        else:
            hi = mid
        print(f"    iter {it+1:2d}: c={mid:.6f} -> {'FEAS' if ok else 'INFEAS'} ({st}) | bracket=[{lo:.6f}, {hi:.6f}]", flush=True)

    return {
        "mode": mode_name, "n": n, "n_colors": n_colors,
        "N_H": N_H, "num_blocks": len(blocks), "max_block_nf": max(b["nf"] for b in blocks),
        "c_lo_feas": round(lo, 6), "c_hi_infeas": round(hi, 6),
        "best_phi_nonzero": sum(1 for v in (best_phi or []) if v > 1e-5),
    }


def main():
    t0 = time.time()
    print("=" * 78, flush=True)
    print("ATTACK 1: EXACT FLAG-ALGEBRA + VENDORED OAI + BILATERAL SDP SOLVER", flush=True)
    print("=" * 78, flush=True)
    results = []

    # STAGE 1: 1-color n = 4 (fast calibration: Razborov vs Exact Out-Regularity)
    print("\n--- STAGE 1: 1-Color n=4 Calibration ---", flush=True)
    g4_1 = enum_tf_graphs(4, 1)
    print(f"  n=4 1-color TF graphs: {len(g4_1)}", flush=True)
    b4_1 = build_flag_product_tables(g4_1, 4, 1, [(0, 2), (2, 3)])
    d4_1 = build_root_degree_constraints(g4_1, 4, 1)
    for m in ("razborov", "outreg"):
        r = solve_flag_sdp(4, 1, m, [], g4_1, b4_1, d4_1)
        results.append(r)
        print(f"  >>> RESULT n=4 1-color {m}: c* in [{r.get('c_lo_feas')}, {r.get('c_hi_infeas')}]", flush=True)

    # STAGE 2: 2-Color & 3-Color n = 3 (instant check of (x,p), (x,y_OAI), (x,p,y_OAI)!)
    print("\n--- STAGE 2: 2-Color & 3-Color n=3 (x, p) and (x, y_OAI) ---", flush=True)
    g3_2 = enum_tf_graphs(3, 2)
    print(f"  n=3 2-color TF graphs: {len(g3_2)}", flush=True)
    b3_2 = build_flag_product_tables(g3_2, 3, 2, [(1, 2)])
    d3_2 = build_root_degree_constraints(g3_2, 3, 2)
    for m in ("bilat_xp", "oai_xy"):
        r = solve_flag_sdp(3, 2, m, [], g3_2, b3_2, d3_2)
        results.append(r)
        print(f"  >>> RESULT n=3 2-color {m}: c* in [{r.get('c_lo_feas')}, {r.get('c_hi_infeas')}]", flush=True)

    g3_3 = enum_tf_graphs(3, 3)
    print(f"  n=3 3-color TF graphs: {len(g3_3)}", flush=True)
    b3_3 = build_flag_product_tables(g3_3, 3, 3, [(1, 2)])
    d3_3 = build_root_degree_constraints(g3_3, 3, 3)
    r33 = solve_flag_sdp(3, 3, "3color_xpy", [], g3_3, b3_3, d3_3)
    results.append(r33)
    print(f"  >>> RESULT n=3 3-color 3color_xpy: c* in [{r33.get('c_lo_feas')}, {r33.get('c_hi_infeas')}]", flush=True)

    # Save early checkpoint!
    with open("/content/attack1_results.json", "w") as f:
        json.dump({"results": results, "elapsed": round(time.time() - t0, 1)}, f, indent=2)

    # STAGE 3: 2-Color n = 4 (THE BIG NEW EXPERIMENT: (x, p) Bilateral & (x, y_OAI) OAI-Coupled!)
    print("\n--- STAGE 3: 2-Color n=4 Bilateral (x, p) & Vendored-OAI (x, y_OAI) ---", flush=True)
    ts = time.time()
    g4_2 = enum_tf_graphs(4, 2)
    print(f"  n=4 2-color TF graphs: {len(g4_2)} (enumerated in {time.time()-ts:.1f}s)", flush=True)
    b4_2 = build_flag_product_tables(g4_2, 4, 2, [(0, 2), (2, 3)])
    d4_2 = build_root_degree_constraints(g4_2, 4, 2)
    print(f"  Built {len(b4_2)} PSD blocks (max nf={max(b['nf'] for b in b4_2)}), {len(d4_2[0])} 1-flags in {time.time()-ts:.1f}s", flush=True)
    for m in ("bilat_xp", "oai_xy"):
        r = solve_flag_sdp(4, 2, m, [], g4_2, b4_2, d4_2)
        results.append(r)
        print(f"  >>> RESULT n=4 2-color {m}: c* in [{r.get('c_lo_feas')}, {r.get('c_hi_infeas')}]", flush=True)
        with open("/content/attack1_results.json", "w") as f:
            json.dump({"results": results, "elapsed": round(time.time() - t0, 1)}, f, indent=2)

    # STAGE 4: 1-Color n = 5 (Full Razborov Baseline vs Exact Out-Regularity!)
    print("\n--- STAGE 4: 1-Color n=5 Full Razborov Baseline vs Exact Out-Regularity ---", flush=True)
    ts = time.time()
    g5_1 = enum_tf_graphs(5, 1)
    print(f"  n=5 1-color TF graphs: {len(g5_1)} (enumerated in {time.time()-ts:.1f}s)", flush=True)
    b5_1 = build_flag_product_tables(g5_1, 5, 1, [(1, 3), (3, 4)])
    d5_1 = build_root_degree_constraints(g5_1, 5, 1)
    print(f"  Built {len(b5_1)} PSD blocks (max nf={max(b['nf'] for b in b5_1)}), {len(d5_1[0])} 1-flags in {time.time()-ts:.1f}s", flush=True)
    for m in ("razborov", "outreg"):
        r = solve_flag_sdp(5, 1, m, [], g5_1, b5_1, d5_1)
        results.append(r)
        print(f"  >>> RESULT n=5 1-color {m}: c* in [{r.get('c_lo_feas')}, {r.get('c_hi_infeas')}]", flush=True)
        with open("/content/attack1_results.json", "w") as f:
            json.dump({"results": results, "elapsed": round(time.time() - t0, 1)}, f, indent=2)

    print(f"\nATTACK 1 COMPLETE in {time.time() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
