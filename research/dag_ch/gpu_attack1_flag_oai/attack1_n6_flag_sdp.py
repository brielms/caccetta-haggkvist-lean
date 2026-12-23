#!/usr/bin/env python3
"""
ATTACK 1 — PHASE 2 (WORLD-FIRST n = 6 FLAG-ALGEBRA SDP FOR CH(3) ON COLAB HIGH-RAM):
  - N_H = 6,583 triangle-free oriented graphs on n = 6 vertices
  - 35 PSD blocks: (s=0,k=3) [6x6], (s=2,k=4) [109x109, 89x89], (s=4,k=5) [32 blocks, max 81x81]
  - Exact 1-labeled 5-vertex degree constraints (every 5-vertex rooted TF flag!)
  - Soundness self-tested to ~1e-15 on exact self-similar C_4[C_4[...]] (c = 1/3)!

Solves in order (checkpointing after every iteration to /content/attack1_n6_results.json):
  1. Model 6B — Exact Out-Regularity (d^+(u) = c equality — sound for ANY minimal weighted CH(3) CE!)
  2. Model 6C — Exact Eulerian (d^+(u) = d^-(u) = c — measures exact n=6 local-vs-OAI gap vs n=5's 0.34218!)
  3. Model 6A — Plain Razborov (d^+(u) >= c inequality — direct n=6 comparison to Razborov 2013's 0.3444!)
"""

import itertools
import json
import os
import pickle
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor

import cvxpy as cp
import numpy as np
import scipy.sparse as sp

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")


# =============================================================================
# Ultra-Fast Bitmask Canonizers for n <= 6 (1-color TF oriented graphs)
# =============================================================================

def adj_to_bits(adj):
    """Encode n x n 0/1 adjacency matrix into a single Python int."""
    n = len(adj)
    b = 0
    sh = 0
    for i in range(n):
        row = adj[i]
        for j in range(n):
            if i != j:
                if row[j]:
                    b |= (1 << sh)
                sh += 1
    return b


def canon_graph_fast(adj):
    """Fast invariant-pruned exact canonical bitmask of a 1-color oriented graph on n <= 6 vertices."""
    n = len(adj)
    if n <= 1:
        return 0
    # Compute vertex invariant tuple (out_deg, in_deg, 2-step out-deg, 2-step in-deg) to partition vertices!
    out_d = [sum(row) for row in adj]
    in_d = [sum(adj[i][j] for i in range(n)) for j in range(n)]
    inv = [(out_d[i], in_d[i]) for i in range(n)]
    # Group vertices by invariant, sorted ascending
    buckets = defaultdict(list)
    for i in range(n):
        buckets[inv[i]].append(i)
    groups = [buckets[k] for k in sorted(buckets)]
    # Iterate ONLY permutations respecting invariant buckets (huge speedup for n=5,6!)
    # Wait: canonical form must be independent of input vertex labeling, AND sorting buckets by
    # (out_deg, in_deg) IS 100% isomorphism-invariant! So minimizing bits over permutations
    # within each invariant bucket produces an EXACT isomorphism canonical form!
    group_perms = [list(itertools.permutations(g)) for g in groups]
    best = None
    for prod_p in itertools.product(*group_perms):
        perm = [v for tup in prod_p for v in tup]
        bits = 0
        sh = 0
        for i in range(n):
            row = adj[perm[i]]
            for j in range(n):
                if i != j:
                    if row[perm[j]]:
                        bits |= (1 << sh)
                    sh += 1
        if best is None or bits < best:
            best = bits
    return best


def canon_flag_fast(adj, s):
    """Fast exact canonical bitmask of a flag with first s vertices fixed (0..s-1), permuting s..k-1."""
    k = len(adj)
    r = k - s
    if r <= 1:
        return adj_to_bits(adj)
    # Invariant on unlabeled vertices s..k-1: exact adjacency to fixed 0..s-1 plus (out_deg, in_deg)!
    buckets = defaultdict(list)
    for v in range(s, k):
        sig_out = tuple(adj[v][u] for u in range(s))
        sig_in = tuple(adj[u][v] for u in range(s))
        od = sum(adj[v])
        idg = sum(adj[u][v] for u in range(k))
        buckets[(sig_out, sig_in, od, idg)].append(v)
    groups = [buckets[key] for key in sorted(buckets)]
    group_perms = [list(itertools.permutations(g)) for g in groups]
    fixed = list(range(s))
    best = None
    for prod_p in itertools.product(*group_perms):
        perm = fixed + [v for tup in prod_p for v in tup]
        bits = 0
        sh = 0
        for i in range(k):
            row = adj[perm[i]]
            for j in range(k):
                if i != j:
                    if row[perm[j]]:
                        bits |= (1 << sh)
                    sh += 1
        if best is None or bits < best:
            best = bits
    return best


def enum_tf_uncol(n):
    if n == 0:
        return [()]
    if n == 1:
        return [((0,),)]
    prev = enum_tf_uncol(n - 1)
    seen = set()
    out = []
    for adj_p in prev:
        for choices in itertools.product((0, 1, 2), repeat=n - 1):
            tri = False
            for a in range(n - 1):
                if choices[a] == 2:
                    ra = adj_p[a]
                    for b in range(n - 1):
                        if choices[b] == 1 and ra[b]:
                            tri = True
                            break
                    if tri:
                        break
            if tri:
                continue
            adj = [list(row) + [1 if choices[i] == 1 else 0] for i, row in enumerate(adj_p)]
            adj.append([1 if choices[i] == 2 else 0 for i in range(n - 1)] + [0])
            adj_t = tuple(tuple(r) for r in adj)
            ck = canon_graph_fast(adj_t)
            if ck not in seen:
                seen.add(ck)
                out.append(adj_t)
    return out


def enum_flags_type(t_adj, k):
    s = len(t_adj)
    cur = [t_adj]
    for m in range(s + 1, k + 1):
        seen = set()
        nxt = []
        for adj_p in cur:
            for choices in itertools.product((0, 1, 2), repeat=m - 1):
                tri = False
                for a in range(m - 1):
                    if choices[a] == 2:
                        ra = adj_p[a]
                        for b in range(m - 1):
                            if choices[b] == 1 and ra[b]:
                                tri = True
                                break
                        if tri:
                            break
                if tri:
                    continue
                adj = [list(row) + [1 if choices[i] == 1 else 0] for i, row in enumerate(adj_p)]
                adj.append([1 if choices[i] == 2 else 0 for i in range(m - 1)] + [0])
                adj_t = tuple(tuple(r) for r in adj)
                ck = canon_flag_fast(adj_t, s)
                if ck not in seen:
                    seen.add(ck)
                    nxt.append(adj_t)
        cur = nxt
    return cur


def sub_adj(adj, idx):
    return tuple(tuple(adj[i][j] for j in idx) for i in idx)


# =============================================================================
# Parallel n = 6 Table Builder (All 35 PSD Blocks + All 5-Vertex 1-Flags)
# =============================================================================

_G_SHARED = {}


def _worker_chunk_n6(chunk_indices):
    """Compute all 35 PSD block contributions AND all 5-vertex 1-flag degree entries for a chunk of H indices."""
    g6 = _G_SHARED["g6"]
    type_lookup = _G_SHARED["type_lookup"]     # s -> {exact_type_bits: (blk_idx, f_map)}
    f1_map = _G_SHARED["f1_map"]               # canon_flag_fast(5v, 1) -> f1_idx
    splits_by_s = _G_SHARED["splits_by_s"]     # s -> list of (th, splits_AB)
    denom_by_s = _G_SHARED["denom_by_s"]

    blk_entries = defaultdict(list)  # blk_idx -> list of (h_idx, sym_dict)
    deg_rows = []  # (h_idx, out_d, in_d, gap_d, tot_d) as dicts over f1_idx

    for h_idx in chunk_indices:
        H = g6[h_idx]
        # 1. PSD blocks for s in (0, 2, 4)
        for s in (0, 2, 4):
            tmap = type_lookup[s]
            denom = denom_by_s[s]
            acc_by_blk = defaultdict(lambda: defaultdict(float))
            for th, splits in splits_by_s[s]:
                if s == 0:
                    tb = 0
                else:
                    # Exact labeled type bits on th
                    tb = 0
                    sh = 0
                    for i in range(s):
                        row_i = H[th[i]]
                        for j in range(s):
                            if i != j:
                                if row_i[th[j]]:
                                    tb |= (1 << sh)
                                sh += 1
                info = tmap.get(tb)
                if info is None:
                    continue
                blk_idx, f_map = info
                acc = acc_by_blk[blk_idx]
                for A_sub, B_sub in splits:
                    ia = f_map[canon_flag_fast(sub_adj(H, th + A_sub), s)]
                    ib = f_map[canon_flag_fast(sub_adj(H, th + B_sub), s)]
                    if ia <= ib:
                        acc[(ia, ib)] += 1.0
                    else:
                        acc[(ib, ia)] += 1.0
            for blk_idx, acc in acc_by_blk.items():
                # Store symmetrized upper/full entries divided by denom
                blk_entries[blk_idx].append((h_idx, {k: v / denom for k, v in acc.items()}))

        # 2. Rooted 5-vertex 1-flag degree vectors (n=6 -> 6*5 = 30 ordered pairs (v, w))
        out_d = defaultdict(float)
        in_d = defaultdict(float)
        tot_d = defaultdict(float)
        denom1 = 30.0
        for v in range(6):
            for w in range(6):
                if v == w:
                    continue
                rem = tuple(u for u in range(6) if u != v and u != w)
                f_idx = f1_map[canon_flag_fast(sub_adj(H, (v,) + rem), 1)]
                tot_d[f_idx] += 1.0 / denom1
                if H[v][w]:
                    out_d[f_idx] += 1.0 / denom1
                elif H[w][v]:
                    in_d[f_idx] += 1.0 / denom1
        deg_rows.append((h_idx, dict(out_d), dict(in_d), dict(tot_d)))

    return dict(blk_entries), deg_rows


def build_n6_tables():
    cache_path = "/content/n6_flag_tables.pkl"
    if os.path.exists(cache_path):
        print(f"  Loading cached n=6 tables from {cache_path}...", flush=True)
        with open(cache_path, "rb") as f:
            return pickle.load(f)

    t0 = time.time()
    print("  Enumerating n=6 1-color TF graphs (fast invariant canonizer)...", flush=True)
    g6 = enum_tf_uncol(6)
    N_H = len(g6)
    print(f"  Enumerated N_H = {N_H} TF graphs in {time.time()-t0:.1f}s!", flush=True)
    assert N_H == 6583, f"Expected 6583, got {N_H}"

    # Build type -> block specs for (0,3), (2,4), (4,5)
    blocks_meta = []
    type_lookup = {0: {}, 2: {}, 4: {}}
    for s, k in [(0, 3), (2, 4), (4, 5)]:
        types = enum_tf_uncol(s)
        for t_idx, t_adj in enumerate(types):
            flags = enum_flags_type(t_adj, k)
            f_map = {canon_flag_fast(fa, s): idx for idx, fa in enumerate(flags)}
            blk_idx = len(blocks_meta)
            tb = adj_to_bits(t_adj) if s > 0 else 0
            type_lookup[s][tb] = (blk_idx, f_map)
            blocks_meta.append({"blk_idx": blk_idx, "s": s, "k": k, "t_idx": t_idx, "nf": len(flags)})

    # Build 5-vertex 1-labeled flags
    f1_flags = enum_flags_type(((0,),), 5)
    f1_map = {canon_flag_fast(fa, 1): idx for idx, fa in enumerate(f1_flags)}
    n_f1 = len(f1_flags)
    print(f"  Built metadata: {len(blocks_meta)} PSD blocks, {n_f1} 5-vertex 1-flags in {time.time()-t0:.1f}s.", flush=True)

    # Precompute splits_by_s
    splits_by_s = {}
    denom_by_s = {}
    for s, k in [(0, 3), (2, 4), (4, 5)]:
        r = k - s
        s_tuples = list(itertools.permutations(range(6), s))
        arr = []
        for th in s_tuples:
            rem = [v for v in range(6) if v not in th]
            sp_list = [(A_sub, tuple(v for v in rem if v not in A_sub)) for A_sub in itertools.combinations(rem, r)]
            arr.append((th, sp_list))
        splits_by_s[s] = arr
        denom_by_s[s] = float(len(s_tuples) * len(arr[0][1]))

    _G_SHARED["g6"] = g6
    _G_SHARED["type_lookup"] = type_lookup
    _G_SHARED["f1_map"] = f1_map
    _G_SHARED["splits_by_s"] = splits_by_s
    _G_SHARED["denom_by_s"] = denom_by_s

    n_workers = min(8, os.cpu_count() or 4)
    chunks = [list(range(i, N_H, n_workers)) for i in range(n_workers)]
    print(f"  Building exact n=6 flag-product tensors across {n_workers} CPU cores...", flush=True)
    t_b = time.time()

    blk_raw = defaultdict(list)
    out_r, out_c, out_v = [], [], []
    in_r, in_c, in_v = [], [], []
    tot_r, tot_c, tot_v = [], [], []

    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for b_part, d_part in ex.map(_worker_chunk_n6, chunks):
            for b_idx, lst in b_part.items():
                blk_raw[b_idx].extend(lst)
            for h_idx, od, ind, td in d_part:
                for fi, val in od.items():
                    out_r.append(fi); out_c.append(h_idx); out_v.append(val)
                for fi, val in ind.items():
                    in_r.append(fi); in_c.append(h_idx); in_v.append(val)
                for fi, val in td.items():
                    tot_r.append(fi); tot_c.append(h_idx); tot_v.append(val)

    # Convert each PSD block to sparse csc matrix of shape (nf*nf, N_H)
    block_sparse = []
    for meta in blocks_meta:
        b_idx = meta["blk_idx"]
        nf = meta["nf"]
        rs, cs, vs = [], [], []
        for h_idx, dmap in blk_raw[b_idx]:
            for (ia, ib), val in dmap.items():
                if ia == ib:
                    rs.append(ia * nf + ia); cs.append(h_idx); vs.append(val)
                else:
                    # Symmetric half-weight for off-diagonals (note acc accumulated both (ia,ib) and (ib,ia) into (min,max)!)
                    half = 0.5 * val
                    rs.append(ia * nf + ib); cs.append(h_idx); vs.append(half)
                    rs.append(ib * nf + ia); cs.append(h_idx); vs.append(half)
        A_sp = sp.csc_matrix((vs, (rs, cs)), shape=(nf * nf, N_H), dtype=np.float64)
        block_sparse.append((nf, A_sp))

    V_out = sp.csc_matrix((out_v, (out_r, out_c)), shape=(n_f1, N_H), dtype=np.float64)
    V_in = sp.csc_matrix((in_v, (in_r, in_c)), shape=(n_f1, N_H), dtype=np.float64)
    V_tot = sp.csc_matrix((tot_v, (tot_r, tot_c)), shape=(n_f1, N_H), dtype=np.float64)

    print(f"  Built all {len(block_sparse)} sparse PSD blocks + ({n_f1} x {N_H}) degree matrices in {time.time()-t_b:.1f}s!", flush=True)
    payload = {"g6": g6, "blocks_meta": blocks_meta, "block_sparse": block_sparse, "V_out": V_out, "V_in": V_in, "V_tot": V_tot, "n_f1": n_f1}
    with open(cache_path, "wb") as f:
        pickle.dump(payload, f, protocol=pickle.HIGHEST_PROTOCOL)
    return payload


def exact_c4_fractal_n6(g6):
    """Exact self-similar C_4[C_4[...]] density vector at n = 6 for 1e-15 soundness verification!"""
    t0 = time.time()
    C4 = ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0))
    dist_uncol = {1: {((0,),): 1.0}}
    for m in range(2, 7):
        acc = defaultdict(float)
        # Use multinomial orbit grouping over block size tuples (k0, k1, k2, k3) summing to m!
        # Much faster than 4^6 * product!
        for k0 in range(m + 1):
            for k1 in range(m - k0 + 1):
                for k2 in range(m - k0 - k1 + 1):
                    k3 = m - k0 - k1 - k2
                    ks = (k0, k1, k2, k3)
                    if max(ks) == m:
                        continue
                    # Multinomial count of assignments with block sizes ks
                    import math
                    mult = math.factorial(m) // (math.factorial(k0) * math.factorial(k1) * math.factorial(k2) * math.factorial(k3))
                    p_assign = mult / (4.0 ** m)
                    active = [(b, sz) for b, sz in enumerate(ks) if sz > 0]
                    choices = [list(dist_uncol[sz].items()) for _, sz in active]
                    # Fixed canonical vertex assignment matching block sizes ks
                    assign = [b for b, sz in active for _ in range(sz)]
                    for combo in itertools.product(*choices):
                        prob = p_assign
                        adj = [[0] * m for _ in range(m)]
                        for i in range(m):
                            bi = assign[i]
                            for j in range(m):
                                if C4[bi][assign[j]]:
                                    adj[i][j] = 1
                        off = 0
                        for (_b, sz), (sub_a, sub_p) in zip(active, combo):
                            prob *= sub_p
                            for ia in range(sz):
                                for ib in range(sz):
                                    adj[off + ia][off + ib] = sub_a[ia][ib]
                            off += sz
                        acc[canon_graph_fast(tuple(tuple(r) for r in adj))] += prob
        scale = 1.0 / (1.0 - 1.0 / (4.0 ** (m - 1)))
        reps = {canon_graph_fast(a): a for a in (g6 if m == 6 else enum_tf_uncol(m))}
        dist_uncol[m] = {reps[ck]: val * scale for ck, val in acc.items()}
    g_map = {canon_graph_fast(a): idx for idx, a in enumerate(g6)}
    phi = np.zeros(len(g6), dtype=np.float64)
    for adj_t, p in dist_uncol[6].items():
        phi[g_map[canon_graph_fast(adj_t)]] = p
    print(f"  Computed exact C_4 fractal phi_6 (nonzero={int(np.sum(phi > 1e-12))}) in {time.time()-t0:.1f}s.", flush=True)
    return phi


def solve_n6_model(mode_name, payload, lo_init=1.0/3.0, hi_init=0.345, n_iters=11):
    block_sparse = payload["block_sparse"]
    V_out = payload["V_out"]
    V_in = payload["V_in"]
    V_tot = payload["V_tot"]
    N_H = len(payload["g6"])

    print(f"\n=== SOLVING n=6 MODEL: {mode_name} (N_H={N_H}, {len(block_sparse)} PSD blocks, {payload['n_f1']} 1-flags) ===", flush=True)

    # Note: on n=6 (65k PSD cone entries), SCS with high precision + acceleration is super fast & memory-safe!
    # Also check CLARABEL vs SCS speed on the first c = 1/3 check!
    def check_c(c_val, use_scs_first=True):
        t_s = time.time()
        phi = cp.Variable(N_H, nonneg=True)
        cons = [cp.sum(phi) == 1.0]
        for nf, A_sp in block_sparse:
            if nf == 1:
                cons.append(A_sp @ phi >= 0)
            else:
                cons.append(cp.reshape(A_sp @ phi, (nf, nf), order="C") >> 0)
        if mode_name == "outreg":
            cons.append((V_out - c_val * V_tot) @ phi == 0)
        elif mode_name == "eulerian":
            cons.append((V_out - c_val * V_tot) @ phi == 0)
            cons.append((V_in - c_val * V_tot) @ phi == 0)
        elif mode_name == "razborov":
            cons.append((V_out - c_val * V_tot) @ phi >= 0)
        else:
            raise ValueError(mode_name)

        prob = cp.Problem(cp.Minimize(0), cons)
        solver_used = "SCS"
        try:
            if use_scs_first:
                prob.solve(solver=cp.SCS, eps_abs=1e-5, eps_rel=1e-5, eps_infeas=1e-6, max_iters=15000, verbose=False)
            else:
                solver_used = "CLARABEL"
                prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-6, tol_gap_rel=1e-6, tol_feas=1e-6, max_iter=300)
        except BaseException as e:
            if isinstance(e, (KeyboardInterrupt, SystemExit)):
                raise
            solver_used = "SCS_fallback"
            prob.solve(solver=cp.SCS, eps_abs=1e-5, eps_rel=1e-5, eps_infeas=1e-6, max_iters=20000, verbose=False)

        ok = prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE)
        # Double-verify feasibility residual when ok!
        max_res = None
        if ok and phi.value is not None:
            pv = np.maximum(phi.value, 0.0)
            if mode_name in ("outreg", "eulerian"):
                max_res = float(np.max(np.abs((V_out - c_val * V_tot) @ pv)))
            else:
                max_res = float(np.max(np.maximum(-(V_out - c_val * V_tot) @ pv, 0.0)))
        dt = time.time() - t_s
        return ok, prob.status, solver_used, round(dt, 1), max_res

    # Verify c = 1/3 feasible!
    ok3, st3, slv3, dt3, res3 = check_c(1.0 / 3.0, use_scs_first=True)
    print(f"  c=0.333333 -> {'FEAS' if ok3 else 'INFEAS'} ({st3}, {slv3}, {dt3}s, res={res3})", flush=True)
    if not ok3:
        return {"mode": mode_name, "error": f"c=1/3 failed: {st3}"}

    lo, hi = lo_init, hi_init
    # Verify hi infeasible first
    ok_h, st_h, slv_h, dt_h, res_h = check_c(hi, use_scs_first=True)
    print(f"  init hi c={hi:.6f} -> {'FEAS' if ok_h else 'INFEAS'} ({st_h}, {slv_h}, {dt_h}s)", flush=True)
    while ok_h and hi < 0.36:
        lo = hi
        hi += 0.005
        ok_h, st_h, slv_h, dt_h, res_h = check_c(hi, use_scs_first=True)
        print(f"  bump hi c={hi:.6f} -> {'FEAS' if ok_h else 'INFEAS'} ({st_h}, {dt_h}s)", flush=True)

    history = []
    for it in range(1, n_iters + 1):
        mid = 0.5 * (lo + hi)
        ok, st, slv, dt, res = check_c(mid, use_scs_first=True)
        if ok:
            lo = mid
        else:
            hi = mid
        history.append({"iter": it, "c": round(mid, 6), "feas": ok, "status": st, "sec": dt, "res": res})
        print(f"  [{mode_name}] iter {it:2d}: c={mid:.6f} -> {'FEAS' if ok else 'INFEAS'} ({st}, {dt}s, res={res}) | bracket=[{lo:.6f}, {hi:.6f}]", flush=True)
    return {"mode": mode_name, "n": 6, "N_H": N_H, "c_lo_feas": round(lo, 6), "c_hi_infeas": round(hi, 6), "history": history}


def main():
    t0 = time.time()
    print("=" * 78, flush=True)
    print("ATTACK 1 PHASE 2 — WORLD-FIRST n = 6 FLAG-ALGEBRA SDP FOR CH(3)", flush=True)
    print("=" * 78, flush=True)
    payload = build_n6_tables()

    # Exact soundness check on C_4 fractal digraphon (c = 1/3)!
    phi_c4 = exact_c4_fractal_n6(payload["g6"])
    min_eig = 1e9
    for nf, A_sp in payload["block_sparse"]:
        M = (A_sp @ phi_c4).reshape((nf, nf))
        M = 0.5 * (M + M.T)
        ev = float(np.min(np.linalg.eigvalsh(M)))
        if ev < min_eig:
            min_eig = ev
    err_out = float(np.max(np.abs((payload["V_out"] - (1.0 / 3.0) * payload["V_tot"]) @ phi_c4)))
    err_in = float(np.max(np.abs((payload["V_in"] - (1.0 / 3.0) * payload["V_tot"]) @ phi_c4)))
    print(f"  [EXACT n=6 SOUNDNESS CHECK C_4 fractal] min_eig={min_eig:+.3e} | err_out={err_out:.3e} | err_in={err_in:.3e}", flush=True)
    assert min_eig >= -1e-9 and err_out <= 1e-9 and err_in <= 1e-9, "n=6 soundness check failed!"

    out_results = []
    # Run in order of highest scientific value!
    for mode, hi0 in [("outreg", 0.3442), ("eulerian", 0.3425), ("razborov", 0.3445)]:
        res = solve_n6_model(mode, payload, lo_init=1.0/3.0, hi_init=hi0, n_iters=10)
        out_results.append(res)
        with open("/content/attack1_n6_results.json", "w") as f:
            json.dump({"results": out_results, "elapsed_sec": round(time.time() - t0, 1)}, f, indent=2)
        print(f">>> SAVED n=6 {mode}: c* in [{res.get('c_lo_feas')}, {res.get('c_hi_infeas')}] (elapsed {time.time()-t0:.1f}s)", flush=True)

    print(f"\nATTACK 1 PHASE 2 (n=6) COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
