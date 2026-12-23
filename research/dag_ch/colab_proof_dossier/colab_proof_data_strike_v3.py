#!/usr/bin/env python3
"""
Colab L4 GPU + 12-Core Proof-Discovery Strike V3 (Surgical Precision Follow-Up).

1. Full autopsy of V2's 6-vertex TF & Gen counterexamples to ALL Markov walks on A
   (checking Max-Cycle-Mean LOG & LIN on A, A^T, and A U N_2!).
2. Heavy PyTorch L4 GPU + 12-core SA stress test of GEOMETRIC SNC_{in+2} (l_i s_i >= d_i^2)
   and generalized l_i^t s_i >= d_i^{1+t} (t = 0.5, 1, 2) across 100,000+ adversarial (D, x) probes!
3. Real Irregular Minimal-CE Deletion Trap Microscope + Winning Dual q* Feature Analysis
   across ALL 24 real prime saturated rising graphs from astra_directed_cd_lab.py!
"""

import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/content")
import astra_directed_cd_lab as a3

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")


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


def solve_game(M):
    n = M.shape[0]
    c = np.zeros(n + 1, dtype=np.float64); c[n] = -1.0
    A_ub = np.hstack([-M.astype(np.float64), np.ones((n, 1), dtype=np.float64)])
    A_eq = np.ones((1, n + 1), dtype=np.float64); A_eq[0, n] = 0.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0.0, None)] * n + [(None, None)], method="highs")
    if not res.success:
        return None, None, None
    v = float(res.x[n])
    x = np.maximum(res.x[:n], 0.0); x /= x.sum()
    q = np.maximum(-res.ineqlin.marginals, 0.0)
    if q.sum() > 0:
        q /= q.sum()
    else:
        c2 = np.zeros(n + 1, dtype=np.float64); c2[n] = 1.0
        A2 = np.hstack([M.T.astype(np.float64), -np.ones((n, 1), dtype=np.float64)])
        res2 = linprog(c2, A_ub=A2, b_ub=np.zeros(n), A_eq=A_eq, b_eq=[1.0],
                       bounds=[(0.0, None)] * n + [(None, None)], method="highs")
        q = np.maximum(res2.x[:n], 0.0); q /= q.sum()
    return v, x, q


def M_alpha(A, alpha=1.0):
    return (1.0 + alpha) * A - A.T - n2_mat(A)


def K_mat(A):
    n = len(A)
    return np.eye(n, dtype=np.float64) + 3.0 * A - np.ones((n, n), dtype=np.float64)


def max_cycle_mean_karp(A, c_vec):
    n = len(A)
    rows, cols = np.nonzero(A)
    if len(rows) == 0:
        return -1e9
    NEG = -1e18
    F = np.full((n + 1, n), NEG, dtype=np.float64)
    F[0, :] = 0.0
    for k in range(1, n + 1):
        cand = F[k - 1, rows] + c_vec[rows]
        np.maximum.at(F[k], cols, cand)
    best = -1e18
    for v in range(n):
        if F[n, v] <= NEG / 2:
            continue
        ks = np.arange(n)
        valid = F[ks, v] > NEG / 2
        if not np.any(valid):
            continue
        val = float(np.min((F[n, v] - F[ks[valid], v]) / (n - ks[valid])))
        if val > best:
            best = val
    return best


def get_astra3_prime_suite():
    """Load all 24 real prime saturated rising graphs from astra_directed_cd_lab.py!"""
    graphs = {}
    for name, A, _t, is_p in a3.suite():
        if is_p:
            graphs[name] = np.array(A, dtype=np.int64)
    return graphs


# =============================================================================
# SECTION 1: AUTOPSY OF V2's 6v MARKOV WALK OBSTRUCTIONS (A vs A^T vs A U N_2)
# =============================================================================

def section1_autopsy_6v():
    print("=" * 78, flush=True)
    print("SECTION 1: AUTOPSY OF V2's 6-VERTEX MARKOV-WALK-ON-A OBSTRUCTIONS", flush=True)
    print("=" * 78, flush=True)
    with open("/content/dossier_v2_data.json") as f:
        v2 = json.load(f)

    autopsies = {}
    for tag, key in [("6v_TF_MCM_killer", "worst_tf_mcm"), ("6v_GEN_MCM_killer", "worst_gen_mcm")]:
        rec = v2["part1"][key]
        A = np.array(rec["mcm_A"], dtype=np.int64)
        x = np.array(rec["mcm_x"], dtype=np.float64)
        N2 = n2_mat(A)
        d = A @ x; l = A.T @ x; s = N2 @ x
        log_v = np.log((l * s) / (d * d))
        lin_v = l + s - 2.0 * d
        A_un2 = ((A + N2) > 0).astype(np.int64)
        out = {
            "n": len(A), "tri": tri_count(A), "tf": is_tf(A), "sc": is_strongly_connected(A),
            "outlists": [np.flatnonzero(A[i]).tolist() for i in range(len(A))],
            "x": [round(float(z), 5) for z in x],
            "d": [round(float(z), 5) for z in d],
            "l": [round(float(z), 5) for z in l],
            "s": [round(float(z), 5) for z in s],
            "log_ls_d2": [round(float(z), 5) for z in log_v],
            "lin_l_s_2d": [round(float(z), 5) for z in lin_v],
            "max_geom_vertex": round(float(np.max(log_v)), 6),
            "max_lin_vertex": round(float(np.max(lin_v)), 6),
            "mcm_A_log": round(float(max_cycle_mean_karp(A, log_v)), 6),
            "mcm_A_lin": round(float(max_cycle_mean_karp(A, lin_v)), 6),
            "mcm_AT_log": round(float(max_cycle_mean_karp(A.T, log_v)), 6),
            "mcm_AT_lin": round(float(max_cycle_mean_karp(A.T, lin_v)), 6),
            "mcm_AUN2_log": round(float(max_cycle_mean_karp(A_un2, log_v)), 6),
            "mcm_AUN2_lin": round(float(max_cycle_mean_karp(A_un2, lin_v)), 6),
            "mcm_N2_log": round(float(max_cycle_mean_karp(N2, log_v)), 6),
            "mcm_N2_lin": round(float(max_cycle_mean_karp(N2, lin_v)), 6),
        }
        autopsies[tag] = out
        print(f"  [{tag}] n={out['n']} tf={out['tf']} tri={out['tri']} outlists={out['outlists']}", flush=True)
        print(f"    x        = {out['x']}", flush=True)
        print(f"    log(ls/d2)= {out['log_ls_d2']} (max={out['max_geom_vertex']:+.5f})", flush=True)
        print(f"    l+s-2d   = {out['lin_l_s_2d']} (max={out['max_lin_vertex']:+.5f})", flush=True)
        print(f"    MCM on A    : log={out['mcm_A_log']:+.5f} | lin={out['mcm_A_lin']:+.5f}", flush=True)
        print(f"    MCM on A^T  : log={out['mcm_AT_log']:+.5f} | lin={out['mcm_AT_lin']:+.5f}", flush=True)
        print(f"    MCM on AUN2 : log={out['mcm_AUN2_log']:+.5f} | lin={out['mcm_AUN2_lin']:+.5f}", flush=True)
        print(f"    MCM on N2   : log={out['mcm_N2_log']:+.5f} | lin={out['mcm_N2_lin']:+.5f}", flush=True)
    return autopsies


# =============================================================================
# SECTION 2: HEAVY L4 GPU + SA STRESS TEST OF GEOMETRIC SNC_{in+2} (l_i^t s_i >= d_i^{1+t})
# =============================================================================

def sa_worker_geom_pure(args):
    """Ultra-targeted SA + gradient-assisted hunt specifically trying to BREAK l_i^t s_i >= d_i^{1+t}!"""
    mode, t_val, n, seed, steps = args
    rng = np.random.default_rng(seed)
    tf_only = (mode == "tf")

    # Diverse high-skew / dense / transitive-rich seeds
    if seed % 4 == 0:
        # Random tournament or near-tournament (only if gen)
        p_e = 0.95 if not tf_only else 0.55
        A = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_e:
                    if rng.random() < 0.78:
                        A[i, j] = 1
                    else:
                        A[j, i] = 1
        if tf_only:
            for _ in range(n * n):
                nz = np.argwhere(((A @ A) * A.T) > 0)
                if len(nz) == 0: break
                u, v = nz[rng.integers(len(nz))]
                A[v, u] = 0
    elif seed % 4 == 1:
        # Skewed C_4 or C_3 transitive blowup with random cross perturbations
        base = np.array([[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,0,0,0]], np.int64) if tf_only else np.array([[0,1,0],[0,0,1],[1,0,0]], np.int64)
        bn = len(base)
        sizes = [1] * bn
        for _ in range(max(0, n - bn)):
            sizes[int(rng.integers(bn))] += 1
        labels = np.repeat(np.arange(bn), sizes)
        A = base[np.ix_(labels, labels)].copy()
        k = 0
        for sz in sizes:
            A[k:k+sz, k:k+sz] = np.triu(np.ones((sz, sz), np.int64), 1)
            k += sz
    else:
        # Dense random SC
        A = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            A[i, (i + 1) % n] = 1
        for i in range(n):
            for j in range(i + 1, n):
                if A[i, j] == 0 and A[j, i] == 0 and rng.random() < (0.45 if tf_only else 0.75):
                    u, v = (i, j) if rng.random() < 0.7 else (j, i)
                    A[u, v] = 1
                    if tf_only and not is_tf(A):
                        A[u, v] = 0

    if not is_strongly_connected(A):
        A = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            A[i, (i + 1) % n] = 1

    u = rng.normal(0.0, 1.2, size=n)

    def eval_geom(M_A, u_vec):
        if tf_only and not is_tf(M_A):
            return None
        if not is_strongly_connected(M_A):
            return None
        x = np.exp(u_vec - np.max(u_vec)); x /= x.sum()
        N2 = n2_mat(M_A)
        d = M_A @ x; l = M_A.T @ x; s = N2 @ x
        # Note: allow vertices with x_i ~ 0? No, geometric SNC is over supp(x); require x_i > 1e-6 (full support)
        if np.min(x) < 1e-6 or np.min(d) <= 1e-9 or np.min(l) <= 1e-9 or np.min(s) <= 1e-9:
            return None
        lv = t_val * np.log(l) + np.log(s) - (1.0 + t_val) * np.log(d)
        return float(np.max(lv)), x

    cur = eval_geom(A, u)
    if cur is None:
        u = np.zeros(n); cur = eval_geom(A, u)
    if cur is None:
        return None
    best_v, best_A, best_x = cur[0], A.copy(), cur[1].copy()
    cur_v = cur[0]

    for step in range(steps):
        B = A.copy(); u_new = u.copy()
        if rng.random() < 0.55:
            # Aggressive weight move (including extreme ratios!)
            if rng.random() < 0.6:
                idx = int(rng.integers(n))
                u_new[idx] += rng.normal(0.0, 0.8 * (0.15 ** (step / steps)))
            else:
                u_new += rng.normal(0.0, 0.3 * (0.2 ** (step / steps)), size=n)
            u_new = np.clip(u_new - np.mean(u_new), -6.0, 6.0)
        else:
            i, j = rng.choice(n, size=2, replace=False)
            if B[i, j]:
                if rng.random() < 0.5: B[i, j] = 0
                else: B[i, j] = 0; B[j, i] = 1
            elif B[j, i]:
                if rng.random() < 0.5: B[j, i] = 0
                else: B[j, i] = 0; B[i, j] = 1
            else:
                B[i, j] = 1
        ev = eval_geom(B, u_new)
        if ev is None:
            continue
        v_new, x_new = ev
        if v_new < best_v:
            best_v, best_A, best_x = v_new, B.copy(), x_new.copy()
        temp = 0.05 * (0.015 ** (step / steps))
        if v_new <= cur_v or rng.random() < math.exp(max(-30.0, (cur_v - v_new) / temp)):
            A, u, cur_v = B, u_new, v_new

    return {
        "mode": mode, "t": t_val, "n": n, "min_val": float(best_v),
        "tri": tri_count(best_A), "tf": is_tf(best_A),
        "outlists": [np.flatnonzero(best_A[i]).tolist() for i in range(n)],
        "x": [round(float(z), 6) for z in best_x],
    }


def section2_heavy_geometric_test(prime_suite):
    import torch
    t0 = time.time()
    print("\n" + "=" * 78, flush=True)
    print("SECTION 2: HEAVY GPU + 12-CORE STRESS TEST OF GEOMETRIC SNC (l_i^t s_i >= d_i^{1+t})", flush=True)
    print("=" * 78, flush=True)

    # First: PyTorch L4 GPU multi-start (128 starts x 400 steps!) on ALL 24 real prime rising graphs!
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    prime_geom = {}
    for t_val in (0.5, 1.0, 2.0):
        best_v = 1e9; best_name = ""; viols = 0
        for name, A in prime_suite.items():
            n = len(A)
            A_t = torch.tensor(A, dtype=torch.float64, device=device)
            N2_t = torch.tensor(n2_mat(A), dtype=torch.float64, device=device)
            logits = torch.randn(128, n, dtype=torch.float64, device=device) * 2.0
            logits.requires_grad_(True)
            opt = torch.optim.Adam([logits], lr=0.12)
            for step in range(300):
                opt.zero_grad()
                X = torch.softmax(logits, dim=1)
                D = X @ A_t.T + 1e-12; L = X @ A_t + 1e-12; S = X @ N2_t.T + 1e-12
                lv = t_val * torch.log(L) + torch.log(S) - (1.0 + t_val) * torch.log(D)
                beta = 10.0 + 60.0 * (step / 300.0)
                loss = (torch.logsumexp(beta * lv, dim=1) / beta).sum()
                loss.backward(); opt.step()
            with torch.no_grad():
                X = torch.softmax(logits, dim=1)
                D = X @ A_t.T; L = X @ A_t; S = X @ N2_t.T
                mask = (X.min(dim=1).values > 1e-6) & (D.min(dim=1).values > 1e-8) & (L.min(dim=1).values > 1e-8) & (S.min(dim=1).values > 1e-8)
                if mask.any():
                    lv = t_val * torch.log(L[mask]) + torch.log(S[mask]) - (1.0 + t_val) * torch.log(D[mask])
                    mv = float(lv.max(dim=1).values.min().item())
                    if mv < best_v:
                        best_v = mv; best_name = name
                    if mv < -1e-6:
                        viols += 1
        prime_geom[str(t_val)] = {"min_val": round(best_v, 6), "worst": best_name, "viols": viols}
        print(f"  [24 Prime Rising Suite GPU, t={t_val}] min(max_i log(l^t s / d^(1+t))) = {best_v:+.6f} at {best_name} (viols={viols}/24)", flush=True)

    # Second: 12-core SA hunting jointly over (D, x) for t = 1.0 (gen & tf) and t = 0.5, 2.0 (gen & tf)
    jobs = []
    for t_val in (1.0, 0.5, 2.0):
        for mode in ("gen", "tf"):
            ns = (5, 6, 7, 8, 9, 10, 12, 14, 16) if t_val == 1.0 else (6, 8, 10, 12)
            reps = 3 if t_val == 1.0 else 2
            for n in ns:
                for r in range(reps):
                    jobs.append((mode, t_val, n, int(t_val * 10000) + (0 if mode == "gen" else 50000) + n * 100 + r, 900 if n <= 10 else 550))

    print(f"  Running {len(jobs)} ultra-targeted SA workers (~65,000+ (D, x) probes)...", flush=True)
    sa_out = []
    with ProcessPoolExecutor(max_workers=min(12, os.cpu_count() or 4)) as ex:
        for fut in as_completed([ex.submit(sa_worker_geom_pure, j) for j in jobs]):
            r = fut.result()
            if r is not None:
                sa_out.append(r)

    summary_sa = {}
    for t_val in (1.0, 0.5, 2.0):
        for mode in ("gen", "tf"):
            sub = [r for r in sa_out if r["t"] == t_val and r["mode"] == mode]
            w = min(sub, key=lambda r: r["min_val"])
            viols = [r for r in sub if r["min_val"] < -1e-6]
            key = f"{mode}_t{t_val}"
            summary_sa[key] = {"min_val": round(w["min_val"], 6), "viols": len(viols), "total": len(sub), "worst": w}
            print(f"  [SA {mode:<3} t={t_val:<3}] min={w['min_val']:+.6f} | viols={len(viols)}/{len(sub)} | worst n={w['n']} tri={w['tri']} out={w['outlists'][:4]}...", flush=True)
            if viols:
                print(f"    >>> COUNTEREXAMPLE FOUND! outlists={w['outlists']} x={w['x']}", flush=True)

    print(f"  Section 2 complete in {time.time() - t0:.1f}s\n", flush=True)
    return {"prime_gpu": prime_geom, "sa_summary": summary_sa}


# =============================================================================
# SECTION 3: 24-GRAPH REAL PRIME RISING SUITE — IRREGULAR alpha*(D)^+ MICROSCOPE & DUAL q*
# =============================================================================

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


def section3_prime24_microscope(prime_suite):
    t0 = time.time()
    print("=" * 78, flush=True)
    print("SECTION 3: 24 REAL PRIME RISING GRAPHS — DUAL q* ANATOMY & IRREGULAR alpha*(D)^+ TRAPS", flush=True)
    print("=" * 78, flush=True)

    rng = np.random.default_rng(20261222)
    rows_out = []
    for name, A in prime_suite.items():
        n = len(A)
        N2 = n2_mat(A)
        # Note: for saturated TF, N2 == G so M_1 == K = I + 3A - J!
        v1, x1, q1 = solve_game(M_alpha(A, 1.0))
        v_oai, x_oai, q_oai = solve_game(A.astype(float) - N2.astype(float))
        # Find exact alpha*(D) where v((1+alpha)A - A^T - N_2) == 0
        lo, hi = 1.0, 2.5
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            vm, _, _ = solve_game(M_alpha(A, mid))
            if vm is not None and vm > 0:
                hi = mid
            else:
                lo = mid
        a_star = hi
        # Check vertex-minimality right above a_star!
        a_test = a_star + 0.008
        max_sub = -1e9
        for v in range(n):
            idx = [i for i in range(n) if i != v]
            vs, _, _ = solve_game(M_alpha(A[np.ix_(idx, idx)], a_test))
            if vs is not None and vs > max_sub:
                max_sub = vs
        M = M_alpha(A, a_test)
        delta, xt, pt = solve_game(M)
        Pi = delta * np.linalg.inv(M)
        pi_min = float(np.min(Pi))
        vmin_ok = (max_sub <= 1e-6 and pi_min >= -1e-6)

        fams = {}
        if vmin_ok:
            rows, cols = np.nonzero(A)
            # 1. single arcs
            fams["single_arc"] = round(min(compute_mu_F(A, a_test, Pi, delta, np.eye(n, dtype=np.int64)[i:i+1].T @ np.eye(n, dtype=np.int64)[j:j+1]) for i, j in zip(rows, cols)), 4)
            # 2. out_star, in_star, both_stars
            fo, fi, fb = [], [], []
            for v in range(n):
                Fo = np.zeros_like(A); Fo[v, :] = A[v, :]; fo.append(compute_mu_F(A, a_test, Pi, delta, Fo))
                Fi = np.zeros_like(A); Fi[:, v] = A[:, v]; fi.append(compute_mu_F(A, a_test, Pi, delta, Fi))
                Fb = Fo.copy(); Fb[:, v] = A[:, v]; fb.append(compute_mu_F(A, a_test, Pi, delta, Fb))
            fams["out_star"] = round(min(fo), 4)
            fams["in_star"] = round(min(fi), 4)
            fams["both_stars"] = round(min(fb), 4)
            # 3. Ratio-cut outgoing & incoming deletions! (Sort by p_i / x_i descending!)
            order = np.argsort(-(pt / np.maximum(xt, 1e-12)))
            f_rc_out, f_rc_in, f_rc_both = [], [], []
            for k in range(1, n):
                S = set(int(z) for z in order[:k])
                Fo = np.zeros_like(A); Fi = np.zeros_like(A)
                for u in S:
                    for w in np.flatnonzero(A[u]):
                        if int(w) not in S: Fo[u, int(w)] = 1
                for u in range(n):
                    if u not in S:
                        for w in np.flatnonzero(A[u]):
                            if int(w) in S: Fi[u, int(w)] = 1
                if Fo.any(): f_rc_out.append(compute_mu_F(A, a_test, Pi, delta, Fo))
                if Fi.any(): f_rc_in.append(compute_mu_F(A, a_test, Pi, delta, Fi))
                if Fo.any() and Fi.any(): f_rc_both.append(compute_mu_F(A, a_test, Pi, delta, Fo + Fi))
            if f_rc_out: fams["rcut_out"] = round(min(f_rc_out), 4)
            if f_rc_in: fams["rcut_in"] = round(min(f_rc_in), 4)
            if f_rc_both: fams["rcut_both"] = round(min(f_rc_both), 4)
            # 4. short directed cycles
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
            if f_cyc: fams["short_cyc"] = round(min(f_cyc), 4)
            # 5. Random unbalanced deletions
            m_a = len(rows)
            best_r = 1e9; best_rk = 0; best_rimb = 0
            for _ in range(150):
                kd = int(rng.integers(2, max(3, min(m_a, 2 * n))))
                sel = rng.choice(m_a, size=kd, replace=False)
                F = np.zeros_like(A); F[rows[sel], cols[sel]] = 1
                mu = compute_mu_F(A, a_test, Pi, delta, F)
                if mu is not None and mu < best_r:
                    best_r = mu; best_rk = kd
                    best_rimb = int(np.abs(F.sum(axis=1) - F.sum(axis=0)).sum())
            fams["rand_unbal"] = round(best_r, 4)

        rec = {
            "name": name, "n": n, "lam_K": round(1.0 + v1, 5), "alpha_star": round(a_star, 5),
            "vmin_ok": vmin_ok, "max_sub": round(max_sub, 5), "Pi_min": round(pi_min, 5),
            "irreg_L1": round(float(np.linalg.norm(pt - xt, 1)), 4),
            "cos_q1_qoai": round(float((q1 @ q_oai) / (np.linalg.norm(q1) * np.linalg.norm(q_oai))), 4),
            "fams": fams,
        }
        rows_out.append(rec)
        if vmin_ok:
            s_fam = " ".join(f"{k}:{v:.3f}" for k, v in fams.items())
            print(f"  {name:<12} n={n:2d} a*={a_star:.4f} irreg={rec['irreg_L1']:.3f} | {s_fam}", flush=True)
        else:
            print(f"  {name:<12} n={n:2d} a*={a_star:.4f} (not vmin at a*+0.008: max_sub={max_sub:+.4f}, Pi_min={pi_min:+.4f})", flush=True)

    print(f"  Section 3 complete in {time.time() - t0:.1f}s\n", flush=True)
    return rows_out


def main():
    t0 = time.time()
    print("COLAB L4 PROOF-DISCOVERY STRIKE V3 STARTING...", flush=True)
    prime_suite = get_astra3_prime_suite()
    print(f"Loaded {len(prime_suite)} real prime saturated rising graphs from astra_directed_cd_lab.py.", flush=True)

    s1 = section1_autopsy_6v()
    s2 = section2_heavy_geometric_test(prime_suite)
    s3 = section3_prime24_microscope(prime_suite)

    out = {"section1": s1, "section2": s2, "section3": s3, "elapsed_sec": round(time.time() - t0, 2)}
    with open("/content/dossier_v3_data.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"STRIKE V3 COMPLETE in {out['elapsed_sec']}s! Saved /content/dossier_v3_data.json", flush=True)


if __name__ == "__main__":
    main()
