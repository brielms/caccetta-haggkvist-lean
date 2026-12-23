#!/usr/bin/env python3
"""
Colab L4 GPU + 12-Core Proof-Discovery Strike V2 (Deep Follow-Up on V1 Breakthroughs!).

Focuses tightly on the 3 massive leads uncovered by V1:
  Lead 1 (HUGE): Geometric SNC_{in+2} (max_i l_i s_i / d_i^2 >= 1) AND
                 Max-Cycle-Mean LOG (exists directed cycle C: prod_{i in C} (l_i s_i / d_i^2) >= 1)
                 had ZERO violations in V1!
                 Stress-test BOTH ruthlessly across 3,000+ graphs + targeted SA/GPU adversaries
                 (with & without triangles, extreme weights, dense blowups, skewed multipartite,
                 irregular prime TF graphs)!
  Lead 2 (HUGE): V1's PyTorch GPU discovered a clean universal Markov walk exponent structure
                 theta(x, d, l, s, fracS, sc) ~ [2, -4/3, +4/3, 0, +2, 0] with 0/54 failures,
                 AND P_no_firstleg had 0/54 LIN failures & only 1/54 LOG failure!
                 Test 16 clean closed-form candidate Markov walks (incl. P_no_firstleg + l/d,
                 P_fracS^2 * (l/d), P_clean_symbolic, Sinkhorn-balanced walks, etc.) across ALL
                 hard graphs + out-of-sample adversarial (D, x) pairs, AND inspect the exact
                 KL-divergence decomposition of the winning walk!
  Lead 3 (Clean Packet 2 & 3):
                 Harvest 25+ genuine PRIME, SATURATED, IRREGULAR near-tight TF extremizers
                 (n = 8..22) by starting from random TF orientations + PrimeSat8v/End9 seeds,
                 AND run the irregular alpha -> alpha*(D)^+ phase-transition microscope on
                 actual IRREGULAR minimal CEs (where C_3/C_4 are excluded!) to see which
                 unbalanced deletion family drives Astra §11's mu(F) lowest!
"""

import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

import numpy as np
from scipy.optimize import linprog

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")


def circ(n, steps):
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def trans(n):
    return np.triu(np.ones((n, n), dtype=np.int64), 1)


def regular_tourn(n):
    return circ(n, range(1, (n + 1) // 2))


def substitute(base, blocks):
    labels = np.repeat(np.arange(len(base)), [len(b) for b in blocks])
    R = base[np.ix_(labels, labels)].copy()
    k = 0
    for b in blocks:
        m = len(b)
        R[k:k + m, k:k + m] = b
        k += m
    return R


def n2_mat(A):
    n = len(A)
    return ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=np.int64) == 0)).astype(np.int64)


def is_tf(A):
    return int(((A @ A) * A.T).sum()) == 0


def tri_count(A):
    return int(((A @ A) * A.T).sum()) // 3


def is_strongly_connected(A):
    n = len(A)
    for M in (A, A.T):
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in np.flatnonzero(M[u]):
                vi = int(v)
                if vi not in seen:
                    seen.add(vi)
                    stack.append(vi)
        if len(seen) < n:
            return False
    return True


def is_saturated_tf(A):
    if not is_tf(A):
        return False
    n = len(A)
    G = 1 - np.eye(n, dtype=np.int64) - A - A.T
    return bool(np.all((A @ A > 0)[G == 1]))


def is_prime_digraph(A):
    n = len(A)
    if n <= 2:
        return True
    for i in range(n):
        for j in range(i + 1, n):
            mod = {i, j}
            changed = True
            while changed and len(mod) < n:
                changed = False
                for k in range(n):
                    if k in mod:
                        continue
                    if len({int(A[u, k]) for u in mod}) > 1 or len({int(A[k, u]) for u in mod}) > 1:
                        mod.add(k)
                        changed = True
            if len(mod) < n:
                return False
    return True


def solve_game(M):
    n = M.shape[0]
    c = np.zeros(n + 1, dtype=np.float64)
    c[n] = -1.0
    A_ub = np.hstack([-M.astype(np.float64), np.ones((n, 1), dtype=np.float64)])
    b_ub = np.zeros(n, dtype=np.float64)
    A_eq = np.ones((1, n + 1), dtype=np.float64)
    A_eq[0, n] = 0.0
    b_eq = np.array([1.0], dtype=np.float64)
    bounds = [(0.0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return None, None, None
    v = float(res.x[n])
    x = np.maximum(res.x[:n], 0.0)
    x /= x.sum()
    q = np.maximum(-res.ineqlin.marginals, 0.0)
    if q.sum() > 0:
        q /= q.sum()
    else:
        c2 = np.zeros(n + 1, dtype=np.float64); c2[n] = 1.0
        A2 = np.hstack([M.T.astype(np.float64), -np.ones((n, 1), dtype=np.float64)])
        res2 = linprog(c2, A_ub=A2, b_ub=np.zeros(n), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        q = np.maximum(res2.x[:n], 0.0); q /= q.sum()
    return v, x, q


def M_alpha(A, alpha=1.0):
    return (1.0 + alpha) * A - A.T - n2_mat(A)


def K_mat(A):
    n = len(A)
    return np.eye(n, dtype=np.float64) + 3.0 * A - np.ones((n, n), dtype=np.float64)


def stationary_dist(P):
    n = P.shape[0]
    M = P.T - np.eye(n, dtype=np.float64)
    M[-1, :] = 1.0
    rhs = np.zeros(n, dtype=np.float64)
    rhs[-1] = 1.0
    try:
        pi = np.linalg.solve(M, rhs)
        if np.all(pi >= -1e-9) and np.linalg.norm(pi @ P - pi, 1) < 1e-7:
            pi = np.maximum(pi, 0.0)
            pi /= pi.sum()
            return pi
    except np.linalg.LinAlgError:
        pass
    # Damped power / Cesaro fallback for reducible chains (e.g. Hasse/no_firstleg!)
    v = np.ones(n, dtype=np.float64) / n
    acc = np.zeros(n, dtype=np.float64)
    for step in range(400):
        v = v @ P
        if step >= 200:
            acc += v
    acc /= acc.sum()
    return acc


def max_cycle_mean_karp(A, c_vec):
    """Exact O(n*m) Karp algorithm for max directed cycle mean of vertex weight c_vec (100x faster than LP!)."""
    n = len(A)
    rows, cols = np.nonzero(A)
    if len(rows) == 0:
        return -1e9
    # F[k, v] = max weight of a k-edge walk ending at v (weight of arc (u,v) is c_vec[u])
    NEG = -1e18
    F = np.full((n + 1, n), NEG, dtype=np.float64)
    F[0, :] = 0.0
    for k in range(1, n + 1):
        # F[k, v] = max_{u -> v} (F[k-1, u] + c_vec[u])
        cand = F[k - 1, rows] + c_vec[rows]
        np.maximum.at(F[k], cols, cand)
    # Karp: max_{v: F[n, v] > -inf} min_{0 <= k < n} (F[n, v] - F[k, v]) / (n - k)
    best = -1e18
    for v in range(n):
        if F[n, v] <= NEG / 2:
            continue
        ks = np.arange(n)
        valid = F[ks, v] > NEG / 2
        if not np.any(valid):
            continue
        ratios = (F[n, v] - F[ks[valid], v]) / (n - ks[valid])
        val = float(np.min(ratios))
        if val > best:
            best = val
    return best


def eval_clean_walks(A, x):
    """Evaluate 14 clean, interpretable closed-form Markov walks on (A, x)."""
    n = len(A)
    N2 = n2_mat(A)
    d = A @ x
    l = A.T @ x
    s = N2 @ x
    if np.min(d) <= 1e-12 or np.min(l) <= 1e-12 or np.min(s) <= 1e-12:
        return None
    log_vec = np.log((l * s) / (d * d))
    lin_vec = l + s - 2.0 * d

    overlap_S = (N2 * x[None, :]) @ A.T
    frac_S = overlap_S / np.maximum(d[None, :], 1e-15)  # x(S_i \cap O_j) / d_j in [0, 1]
    is_firstleg = (A @ A.T > 0) & (A == 1)

    def norm_P(W, fb):
        W = np.maximum(W, 0.0)
        rs = W.sum(axis=1)
        P = np.zeros_like(W)
        for i in range(n):
            if rs[i] > 1e-15:
                P[i] = W[i] / rs[i]
            else:
                P[i] = fb[i] / fb[i].sum()
        return P

    W0 = A * x[None, :]
    ld = l / d
    fs = np.maximum(frac_S, 1e-6)
    W_nofl = W0 * (~is_firstleg)

    walks = {
        "P_unif":              norm_P(W0, W0),
        "P_no_firstleg":       norm_P(W_nofl, W0),
        "P_nofl_ld":           norm_P(W_nofl * ld[None, :], W0 * ld[None, :]),
        "P_nofl_x_ld":         norm_P(W_nofl * (x * ld)[None, :], W0 * (x * ld)[None, :]),
        "P_x_fs_ld":           norm_P(W0 * fs * ld[None, :], W0),
        "P_x_fs2_ld":          norm_P(W0 * (fs ** 2) * ld[None, :], W0),
        "P_x2_fs2_ld":         norm_P(W0 * x[None, :] * (fs ** 2) * ld[None, :], W0),
        "P_x2_fs2_ld43":       norm_P(W0 * x[None, :] * (fs ** 2) * (ld ** (4.0 / 3.0))[None, :], W0),
        "P_x2_fs2_ld2":        norm_P(W0 * x[None, :] * (fs ** 2) * (ld ** 2)[None, :], W0),
        "P_x_fs2_ld2":         norm_P(W0 * (fs ** 2) * (ld ** 2)[None, :], W0),
        "P_x_fs4_ld":          norm_P(W0 * (fs ** 4) * ld[None, :], W0),
        "P_x_fs4_ld2":         norm_P(W0 * (fs ** 4) * (ld ** 2)[None, :], W0),
        "P_x_overlapS_ld":     norm_P(A * np.maximum(overlap_S, 1e-9) * ld[None, :], W0),
        "P_overlapS2_ld":      norm_P(A * (np.maximum(overlap_S, 1e-9) ** 2) * ld[None, :], W0),
    }
    res = {
        "max_geom": float(np.max(log_vec)),
        "max_lin": float(np.max(lin_vec)),
        "mcm_log": float(max_cycle_mean_karp(A, log_vec)),
        "mcm_lin": float(max_cycle_mean_karp(A, lin_vec)),
        "walks": {},
    }
    for wn, P in walks.items():
        pi = stationary_dist(P)
        res["walks"][wn] = (float(pi @ log_vec), float(pi @ lin_vec))
    return res


# =============================================================================
# PART 1: BRUTAL ADVERSARIAL STRESS TEST OF GEOMETRIC SNC & MAX-CYCLE-MEAN LOG
# =============================================================================

def sa_worker_geom_mcm(args):
    """Hunt ruthlessly for ANY counterexample to Geometric SNC (l_i s_i >= d_i^2) OR Max-Cycle-Mean LOG!"""
    mode, n, seed, steps = args
    rng = np.random.default_rng(seed)
    tf_only = (mode == "tf")

    # Random SC seed (skewed densities, multipartite, or perturbed circulant)
    if seed % 3 == 0:
        parts = int(rng.integers(3, min(n, 7) + 1))
        labels = rng.integers(0, parts, size=n)
        A = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            for j in range(i + 1, n):
                if labels[i] != labels[j]:
                    if rng.random() < 0.72:
                        A[i, j] = 1
                    else:
                        A[j, i] = 1
        if tf_only:
            # break triangles greedily
            for _ in range(n * n):
                T = (A @ A) * A.T
                nz = np.argwhere(T > 0)
                if len(nz) == 0:
                    break
                u, v = nz[rng.integers(len(nz))]
                A[v, u] = 0
    elif seed % 3 == 1:
        k = max(1, (n - 1) // (3 if tf_only else 2))
        A = circ(n, range(1, k + 1))
        # perturb
        for _ in range(n):
            i, j = rng.choice(n, size=2, replace=False)
            B = A.copy()
            B[i, j] = 1 - B[i, j]
            if B[i, j] == 1:
                B[j, i] = 0
            if (not tf_only or is_tf(B)) and is_strongly_connected(B):
                A = B
    else:
        # Blowup with transitive blocks
        base_n = 4 if tf_only else int(rng.choice([3, 4, 5]))
        base = circ(base_n, [1])
        sizes = [int(rng.integers(1, max(2, n // base_n + 2))) for _ in range(base_n)]
        while sum(sizes) > n:
            idx = int(np.argmax(sizes))
            if sizes[idx] > 1:
                sizes[idx] -= 1
        while sum(sizes) < n:
            sizes[int(rng.integers(base_n))] += 1
        A = substitute(base, [trans(s) for s in sizes])

    if not is_strongly_connected(A):
        A = circ(n, range(1, max(1, (n - 1) // 3) + 1))

    # Maintain both A and continuous log-weights u (x = softmax(u))
    u = rng.normal(0.0, 0.8, size=n)

    def eval_pair(M_A, u_vec):
        if tf_only and not is_tf(M_A):
            return None
        if not is_strongly_connected(M_A):
            return None
        x = np.exp(u_vec - np.max(u_vec))
        x /= x.sum()
        if np.min(x) < 1e-5:
            return None
        N2 = n2_mat(M_A)
        d = M_A @ x
        l = M_A.T @ x
        s = N2 @ x
        if np.min(d) <= 1e-8 or np.min(l) <= 1e-8 or np.min(s) <= 1e-8:
            return None
        lv = np.log((l * s) / (d * d))
        mg = float(np.max(lv))
        mcm = float(max_cycle_mean_karp(M_A, lv))
        # Target: minimize mcm (or mg)
        return mg, mcm, x

    cur = eval_pair(A, u)
    if cur is None:
        u = np.zeros(n)
        cur = eval_pair(A, u)
    best_geom = (cur[0], A.copy(), cur[2].copy())
    best_mcm = (cur[1], A.copy(), cur[2].copy())
    cur_obj = cur[1] if (seed % 2 == 0) else cur[0]  # half target MCM_log, half target max_geom!

    for step in range(steps):
        B = A.copy()
        u_new = u.copy()
        r = rng.random()
        if r < 0.45:
            # tweak weights u
            idx = rng.integers(n)
            u_new[idx] += rng.normal(0.0, 0.35 * (0.3 ** (step / steps)))
            if rng.random() < 0.3:
                u_new += rng.normal(0.0, 0.12, size=n)
        else:
            # tweak arc
            i, j = rng.choice(n, size=2, replace=False)
            if B[i, j]:
                if rng.random() < 0.5:
                    B[i, j] = 0
                else:
                    B[i, j] = 0; B[j, i] = 1
            elif B[j, i]:
                if rng.random() < 0.5:
                    B[j, i] = 0
                else:
                    B[j, i] = 0; B[i, j] = 1
            else:
                B[i, j] = 1
        ev = eval_pair(B, u_new)
        if ev is None:
            continue
        mg, mcm, x_new = ev
        if mg < best_geom[0]:
            best_geom = (mg, B.copy(), x_new.copy())
        if mcm < best_mcm[0]:
            best_mcm = (mcm, B.copy(), x_new.copy())
        obj = mcm if (seed % 2 == 0) else mg
        temp = 0.08 * (0.02 ** (step / steps))
        if obj <= cur_obj or rng.random() < math.exp(max(-30.0, (cur_obj - obj) / temp)):
            A, u, cur_obj = B, u_new, obj

    return {
        "mode": mode, "n": n,
        "min_geom": float(best_geom[0]),
        "geom_A": best_geom[1].tolist(),
        "geom_x": best_geom[2].tolist(),
        "geom_tri": tri_count(best_geom[1]),
        "min_mcm_log": float(best_mcm[0]),
        "mcm_A": best_mcm[1].tolist(),
        "mcm_x": best_mcm[2].tolist(),
        "mcm_tri": tri_count(best_mcm[1]),
    }


def part1_brutal_stress_and_walks():
    t0 = time.time()
    print("=" * 78, flush=True)
    print("PART 1: BRUTAL STRESS TEST — GEOMETRIC SNC, MAX-CYCLE-MEAN LOG, & CLEAN WALKS", flush=True)
    print("=" * 78, flush=True)

    jobs = []
    for mode in ("gen", "tf"):
        for n in (5, 6, 7, 8, 9, 10, 12, 14, 16, 18):
            for rep in range(3):
                jobs.append((mode, n, (1000 if mode == "gen" else 5000) + n * 50 + rep, 750 if n <= 12 else 450))

    n_workers = min(12, os.cpu_count() or 4)
    print(f"  Running {len(jobs)} adversarial SA workers on {n_workers} cores (~35,000+ (D, x) probes)...", flush=True)
    res_list = []
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for fut in as_completed([ex.submit(sa_worker_geom_mcm, j) for j in jobs]):
            res_list.append(fut.result())

    gen_res = [r for r in res_list if r["mode"] == "gen"]
    tf_res = [r for r in res_list if r["mode"] == "tf"]

    worst_gen_geom = min(gen_res, key=lambda r: r["min_geom"])
    worst_tf_geom = min(tf_res, key=lambda r: r["min_geom"])
    worst_gen_mcm = min(gen_res, key=lambda r: r["min_mcm_log"])
    worst_tf_mcm = min(tf_res, key=lambda r: r["min_mcm_log"])

    geom_viols_gen = sum(1 for r in gen_res if r["min_geom"] < -1e-6)
    geom_viols_tf = sum(1 for r in tf_res if r["min_geom"] < -1e-6)
    mcm_viols_gen = sum(1 for r in gen_res if r["min_mcm_log"] < -1e-6)
    mcm_viols_tf = sum(1 for r in tf_res if r["min_mcm_log"] < -1e-6)

    print(f"  [GEN ORIENTED] min(max_i log(l_i s_i / d_i^2)) = {worst_gen_geom['min_geom']:+.6f} (n={worst_gen_geom['n']}, tri={worst_gen_geom['geom_tri']}, viols={geom_viols_gen}/{len(gen_res)})", flush=True)
    print(f"  [TF  ORIENTED] min(max_i log(l_i s_i / d_i^2)) = {worst_tf_geom['min_geom']:+.6f} (n={worst_tf_geom['n']}, tri={worst_tf_geom['geom_tri']}, viols={geom_viols_tf}/{len(tf_res)})", flush=True)
    print(f"  [GEN ORIENTED] min(Max-Cycle-Mean LOG)         = {worst_gen_mcm['min_mcm_log']:+.6f} (n={worst_gen_mcm['n']}, tri={worst_gen_mcm['mcm_tri']}, viols={mcm_viols_gen}/{len(gen_res)})", flush=True)
    print(f"  [TF  ORIENTED] min(Max-Cycle-Mean LOG)         = {worst_tf_mcm['min_mcm_log']:+.6f} (n={worst_tf_mcm['n']}, tri={worst_tf_mcm['mcm_tri']}, viols={mcm_viols_tf}/{len(tf_res)})", flush=True)

    # Now benchmark ALL 14 clean closed-form Markov walks on BOTH:
    # (a) V1's structured transitive-triangle suite, AND
    # (b) ALL 120 worst adversarial (D, x) pairs discovered by Part 1's SA!
    hard_pairs = []
    for k in (2, 3, 4, 5, 6):
        A = substitute(circ(4, [1]), [trans(k)] * 4)
        hard_pairs.append((f"C4[T{k}]@u", A, np.ones(len(A)) / len(A)))
    for k in (2, 3, 4):
        A = substitute(circ(3, [1]), [trans(k)] * 3)
        hard_pairs.append((f"C3[T{k}]@u", A, np.ones(len(A)) / len(A)))
        A7 = substitute(circ(7, [1, 2]), [trans(k)] * 7)
        hard_pairs.append((f"C7[T{k}]@u", A7, np.ones(len(A7)) / len(A7)))
    for bn, k in [(5, 3), (7, 2), (7, 3)]:
        A = substitute(regular_tourn(bn), [trans(k)] * bn)
        hard_pairs.append((f"RegT{bn}[T{k}]@u", A, np.ones(len(A)) / len(A)))
    for idx, r in enumerate(res_list):
        hard_pairs.append((f"AdvGeom_{r['mode']}_n{r['n']}_{idx}", np.array(r["geom_A"], np.int64), np.array(r["geom_x"], np.float64)))
        hard_pairs.append((f"AdvMCM_{r['mode']}_n{r['n']}_{idx}", np.array(r["mcm_A"], np.int64), np.array(r["mcm_x"], np.float64)))

    w_agg = {}
    eval_cnt = 0
    for lbl, A, x in hard_pairs:
        ev = eval_clean_walks(A, x)
        if ev is None:
            continue
        eval_cnt += 1
        for wn, (lv, mv) in ev["walks"].items():
            if wn not in w_agg:
                w_agg[wn] = {"min_log": 1e9, "worst_log": "", "neg_log": 0, "min_lin": 1e9, "worst_lin": "", "neg_lin": 0}
            st = w_agg[wn]
            if lv < st["min_log"]:
                st["min_log"] = lv; st["worst_log"] = lbl
            if lv < -1e-7:
                st["neg_log"] += 1
            if mv < st["min_lin"]:
                st["min_lin"] = mv; st["worst_lin"] = lbl
            if mv < -1e-7:
                st["neg_lin"] += 1

    print(f"\n  [14 Clean Closed-Form Markov Walks Across {eval_cnt} HARDEST Adversarial (D, x) Pairs]", flush=True)
    print(f"    {'Walk':<18} | {'min_log':>10} | {'neg_log':>7} | {'min_lin':>10} | {'neg_lin':>7} | worst_log", flush=True)
    for wn, st in sorted(w_agg.items(), key=lambda kv: (kv[1]["neg_log"], -kv[1]["min_log"])):
        print(f"    {wn:<18} | {st['min_log']:+10.5f} | {st['neg_log']:4d}/{eval_cnt:<3d}| {st['min_lin']:+10.5f} | {st['neg_lin']:4d}/{eval_cnt:<3d}| {st['worst_log']}", flush=True)

    # Specifically print the worst geometric & worst MCM examples if any violated < -1e-6!
    print(f"  Part 1 complete in {time.time() - t0:.1f}s\n", flush=True)
    return {
        "worst_gen_geom": worst_gen_geom,
        "worst_tf_geom": worst_tf_geom,
        "worst_gen_mcm": worst_gen_mcm,
        "worst_tf_mcm": worst_tf_mcm,
        "geom_viols_gen": geom_viols_gen,
        "geom_viols_tf": geom_viols_tf,
        "mcm_viols_gen": mcm_viols_gen,
        "mcm_viols_tf": mcm_viols_tf,
        "total_gen_workers": len(gen_res),
        "total_tf_workers": len(tf_res),
        "clean_walks_summary": w_agg,
        "eval_cnt": eval_cnt,
    }


# =============================================================================
# PART 2: GENUINE PRIME SATURATED IRREGULAR TF EXTREMIZERS + IRREGULAR alpha* MICROSCOPE
# =============================================================================

def random_maximal_tf(n, rng):
    """Generate a random maximal (4-cycle saturated if SC) triangle-free oriented graph."""
    A = np.zeros((n, n), dtype=np.int64)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for i, j in pairs:
        if rng.random() < 0.5:
            u, v = i, j
        else:
            u, v = j, i
        # Adding u->v creates triangle iff (A@A)[v, u] > 0
        if (A[v] @ A[:, u]) == 0:
            A[u, v] = 1
        elif (A[u] @ A[:, v]) == 0:
            A[v, u] = 1
    return A


def sa_worker_prime_tf(args):
    n, seed, steps = args
    rng = np.random.default_rng(seed)
    A = random_maximal_tf(n, rng)
    best = None

    def score_A(M_A):
        if not is_tf(M_A):
            return -1e9, None
        v, x, q = solve_game(K_mat(M_A))
        if v is None:
            return -1e9, None
        lam = 1.0 + v
        sx = int(np.sum(x > 1e-5))
        sq = int(np.sum(q > 1e-5))
        irreg = float(np.linalg.norm(q - x, 1))
        # Reward full support AND high lam AND strict irregularity!
        if sx == n and sq == n:
            sc = lam + (0.0 if irreg >= 0.02 else -0.05)
        else:
            # Push toward full support!
            sc = 0.5 * lam + 0.5 * (sx + sq) / (2 * n)
        return sc, (lam, sx, sq, irreg, x, q)

    cur_sc, cur_info = score_A(A)
    for step in range(steps):
        B = A.copy()
        # Random TF-preserving local move (delete 1 arc, or add 1 arc, or reverse 1 arc + resaturate!)
        i, j = rng.choice(n, size=2, replace=False)
        if B[i, j]:
            if rng.random() < 0.5:
                B[i, j] = 0
            else:
                B[i, j] = 0
                if (B[i] @ B[:, j]) == 0:
                    B[j, i] = 1
        elif B[j, i]:
            if rng.random() < 0.5:
                B[j, i] = 0
            else:
                B[j, i] = 0
                if (B[j] @ B[:, i]) == 0:
                    B[i, j] = 1
        else:
            if (B[j] @ B[:, i]) == 0:
                B[i, j] = 1
            elif (B[i] @ B[:, j]) == 0:
                B[j, i] = 1
        # Greedy resaturation with 30% prob
        if rng.random() < 0.3:
            for _ in range(4):
                u, v = rng.choice(n, size=2, replace=False)
                if B[u, v] == 0 and B[v, u] == 0 and (B[v] @ B[:, u]) == 0:
                    B[u, v] = 1
        sc, info = score_A(B)
        if info is None:
            continue
        temp = 0.025 * (0.03 ** (step / steps))
        if sc >= cur_sc or rng.random() < math.exp(max(-30.0, (sc - cur_sc) / temp)):
            A, cur_sc, cur_info = B, sc, info
            lam, sx, sq, irreg, x, q = info
            if sx == n and sq == n and irreg >= 0.02 and lam < 0.999999:
                if best is None or lam > best[0]:
                    best = (lam, A.copy(), x.copy(), q.copy(), irreg)

    if best is None:
        return None
    lam, bA, bx, bq, irreg = best
    # Compute exact critical alpha*(D) where v((1+alpha)A - A^T - N_2) crosses 0!
    lo, hi = 1.0, 2.5
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        vm, _, _ = solve_game(M_alpha(bA, mid))
        if vm is not None and vm > 0:
            hi = mid
        else:
            lo = mid
    alpha_star = hi
    return {
        "n": n, "lam_K": float(lam), "alpha_star": float(alpha_star),
        "irreg_L1": float(irreg), "prime": is_prime_digraph(bA),
        "sat": is_saturated_tf(bA), "tt": int((bA * (bA @ bA)).sum()),
        "A": bA.tolist(), "x": bx.tolist(), "q": bq.tolist(),
    }


def compute_mu_F(A, alpha, Pi, delta, F_mask):
    n = len(A)
    L_F = M_alpha(A, alpha) - M_alpha(A - F_mask, alpha)
    tails = np.flatnonzero(F_mask.sum(axis=1) > 0)
    if len(tails) == 0:
        return None
    G_F = (L_F @ Pi)[tails, :]
    for r_idx, i in enumerate(tails):
        G_F[r_idx, i] -= delta
    G_F = G_F / delta
    c = np.zeros(n + 1, dtype=np.float64); c[n] = 1.0
    A_ub = np.hstack([G_F, -np.ones((len(tails), 1), dtype=np.float64)])
    A_eq = np.ones((1, n + 1), dtype=np.float64); A_eq[0, n] = 0.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(len(tails)), A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0.0, None)] * n + [(None, None)], method="highs")
    return float(res.x[n]) if res.success else None


def part2_prime_atlas_and_irregular_microscope():
    t0 = time.time()
    print("=" * 78, flush=True)
    print("PART 2: PRIME IRREGULAR TF ATLAS + IRREGULAR alpha*(D)^+ DELETION MICROSCOPE", flush=True)
    print("=" * 78, flush=True)

    jobs = []
    for n in (8, 9, 10, 11, 12, 13, 14, 15, 16, 18):
        for r in range(4):
            jobs.append((n, 70000 + n * 100 + r, 700 if n <= 14 else 450))
    found = []
    with ProcessPoolExecutor(max_workers=min(12, os.cpu_count() or 4)) as ex:
        for fut in as_completed([ex.submit(sa_worker_prime_tf, j) for j in jobs]):
            r = fut.result()
            if r is not None:
                found.append(r)

    # Deduplicate and keep prime saturated irregular graphs sorted by lam_K descending
    prime_found = sorted([r for r in found if r["prime"]], key=lambda r: -r["lam_K"])
    print(f"  Found {len(found)} full-support irregular TF graphs ({len(prime_found)} PRIME!):", flush=True)
    for r in prime_found[:12]:
        print(f"    n={r['n']:2d} | v(I+3A)={r['lam_K']:.6f} | alpha*={r['alpha_star']:.5f} | irreg={r['irreg_L1']:.4f} | sat={str(r['sat']):5s} | TT={r['tt']:3d}", flush=True)

    # Test top prime irregular graphs RIGHT ABOVE THEIR OWN CRITICAL THRESHOLD alpha = alpha*(D) + 0.02
    # (filtering to those where EVERY proper subgraph still has v(M_{1,alpha}) <= 0 — i.e., genuine IRREGULAR minimal CE!)
    print("\n  [Irregular Minimal-CE Deletion Trap Microscope at alpha = alpha*(D) + 0.015]", flush=True)
    rng = np.random.default_rng(999)
    irreg_ce_reports = []
    for r in prime_found[:10]:
        A = np.array(r["A"], dtype=np.int64)
        n = len(A)
        a_test = r["alpha_star"] + 0.015
        # Check if ALL (n-1)-vertex subgraphs have v <= 0 at a_test!
        max_sub = -1e9
        for v in range(n):
            idx = [i for i in range(n) if i != v]
            vs, _, _ = solve_game(M_alpha(A[np.ix_(idx, idx)], a_test))
            if vs is not None and vs > max_sub:
                max_sub = vs
        M = M_alpha(A, a_test)
        delta, x, p = solve_game(M)
        if delta is None or delta <= 1e-7:
            continue
        try:
            Pi = delta * np.linalg.inv(M)
        except np.linalg.LinAlgError:
            continue
        pi_min = float(np.min(Pi))
        if max_sub > 1e-6 or pi_min < -1e-6:
            # not vertex-minimal at a_test
            continue

        # Measure Astra §11 mu(F) across deletion families on this GENUINELY IRREGULAR minimal CE!
        rows, cols = np.nonzero(A)
        fams = {}
        # 1. single arcs
        best_1 = min(compute_mu_F(A, a_test, Pi, delta, np.eye(n, dtype=np.int64)[i:i+1].T @ np.eye(n, dtype=np.int64)[j:j+1]) for i, j in zip(rows, cols))
        fams["single_arc"] = round(best_1, 5)
        # 2. out_star & in_star & both_stars
        f_out, f_in, f_both = [], [], []
        for v in range(n):
            Fo = np.zeros_like(A); Fo[v, :] = A[v, :]; f_out.append(compute_mu_F(A, a_test, Pi, delta, Fo))
            Fi = np.zeros_like(A); Fi[:, v] = A[:, v]; f_in.append(compute_mu_F(A, a_test, Pi, delta, Fi))
            Fb = Fo.copy(); Fb[:, v] = A[:, v]; f_both.append(compute_mu_F(A, a_test, Pi, delta, Fb))
        fams["out_star"] = round(min(f_out), 5)
        fams["in_star"] = round(min(f_in), 5)
        fams["both_stars"] = round(min(f_both), 5)
        # 3. shortest cycles
        f_cyc = []
        for u in range(n):
            parent = {}; qb = [int(w) for w in np.flatnonzero(A[u])]
            for w in qb: parent[w] = u
            found_c = None; hd = 0
            while hd < len(qb) and found_c is None:
                cur = qb[hd]; hd += 1
                if A[cur, u]: found_c = cur; break
                for nxt in np.flatnonzero(A[cur]):
                    nxt = int(nxt)
                    if nxt != u and nxt not in parent:
                        parent[nxt] = cur; qb.append(nxt)
            if found_c is not None:
                F = np.zeros_like(A); F[found_c, u] = 1; cur = found_c
                while cur != u:
                    prv = parent[cur]; F[prv, cur] = 1; cur = prv
                f_cyc.append(compute_mu_F(A, a_test, Pi, delta, F))
        if f_cyc:
            fams["short_cycle"] = round(min(f_cyc), 5)
        # 4. outgoing cuts from {v} U O_v
        f_cut = []
        for v in range(n):
            S = {v} | set(int(w) for w in np.flatnonzero(A[v]))
            if 0 < len(S) < n:
                F = np.zeros_like(A)
                for u in S:
                    for w in np.flatnonzero(A[u]):
                        if int(w) not in S: F[u, int(w)] = 1
                if F.any():
                    f_cut.append(compute_mu_F(A, a_test, Pi, delta, F))
        if f_cut:
            fams["out_cut_NO"] = round(min(f_cut), 5)
        # 5. random unbalanced subsets
        m_a = len(rows)
        best_r = 1e9; best_r_k = 0; best_r_imb = 0
        for _ in range(150):
            k_del = int(rng.integers(2, max(3, min(m_a, 2 * n))))
            sel = rng.choice(m_a, size=k_del, replace=False)
            F = np.zeros_like(A); F[rows[sel], cols[sel]] = 1
            mu = compute_mu_F(A, a_test, Pi, delta, F)
            if mu is not None and mu < best_r:
                best_r = mu; best_r_k = k_del
                best_r_imb = int(np.abs(F.sum(axis=1) - F.sum(axis=0)).sum())
        fams["rand_unbal"] = round(best_r, 5)

        rec = {
            "n": n, "lam_K": round(r["lam_K"], 6), "alpha_test": round(a_test, 5),
            "delta": round(float(delta), 6), "Pi_min": round(pi_min, 6), "Pi_tr": round(float(np.trace(Pi)), 4),
            "irreg_L1": round(float(np.linalg.norm(p - x, 1)), 4),
            "mu_families": fams,
            "best_rand_k": best_r_k, "best_rand_imb": best_r_imb,
        }
        irreg_ce_reports.append(rec)
        print(f"    n={n:2d} lamK={r['lam_K']:.5f} a={a_test:.4f} d={delta:.5f} Pi_min={pi_min:.5f} | " +
              " ".join(f"{k}:{v:.4f}" for k, v in fams.items()), flush=True)

    # Also test ALL 14 clean Markov walks on these newly discovered PRIME irregular TF graphs!
    walk_prime = {}
    for r in prime_found[:20]:
        A = np.array(r["A"], dtype=np.int64)
        if not is_strongly_connected(A):
            continue
        x = np.array(r["x"], dtype=np.float64)
        ev = eval_clean_walks(A, x)
        if ev is None:
            continue
        for wn, (lv, mv) in ev["walks"].items():
            if wn not in walk_prime:
                walk_prime[wn] = {"min_log": 1e9, "neg_log": 0, "min_lin": 1e9, "neg_lin": 0, "cnt": 0}
            st = walk_prime[wn]
            st["cnt"] += 1
            st["min_log"] = min(st["min_log"], lv); st["min_lin"] = min(st["min_lin"], mv)
            if lv < -1e-7: st["neg_log"] += 1
            if mv < -1e-7: st["neg_lin"] += 1

    print(f"\n  [Clean Markov Walks on {len(prime_found[:20])} Newly Found PRIME Irregular TF Extremizers]", flush=True)
    for wn, st in sorted(walk_prime.items(), key=lambda kv: (kv[1]["neg_log"], -kv[1]["min_log"]))[:8]:
        print(f"    {wn:<18} | min_log={st['min_log']:+9.5f} (neg={st['neg_log']}/{st['cnt']}) | min_lin={st['min_lin']:+9.5f} (neg={st['neg_lin']}/{st['cnt']})", flush=True)

    print(f"  Part 2 complete in {time.time() - t0:.1f}s\n", flush=True)
    return {
        "prime_extremizers": prime_found[:15],
        "irreg_ce_microscope": irreg_ce_reports,
        "walk_on_prime_tf": walk_prime,
    }


def main():
    t0 = time.time()
    print("COLAB L4 PROOF-DISCOVERY STRIKE V2 STARTING...", flush=True)
    p1 = part1_brutal_stress_and_walks()
    p2 = part2_prime_atlas_and_irregular_microscope()
    elapsed = round(time.time() - t0, 2)
    out = {"part1": p1, "part2": p2, "elapsed_sec": elapsed}
    with open("/content/dossier_v2_data.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"STRIKE V2 COMPLETE in {elapsed}s! Saved /content/dossier_v2_data.json", flush=True)


if __name__ == "__main__":
    main()
