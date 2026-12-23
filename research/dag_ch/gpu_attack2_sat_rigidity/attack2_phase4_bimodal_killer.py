#!/usr/bin/env python3
"""
ATTACK 2 — PHASE 4 (SURGICAL BIMODAL-IN-DEGREE SATURATED GAP-PRODUCT KILLER + SPLIT-CORE RISING HUNTER):
  Fixes the Phase 2/3 unweighted-imbal loophole (where C_7^{1,2} + 5 zero-weight sources fooled imbal_L1)
  and tests the exact sharp algebraic criterion discovered from Astra §8.1:
    For an out-regular TF graph with d_i = c = 1/3 - eps:
      d_i^2 > l_i g_i for ALL i  <==>  |l_i - (1-c)/2| > sqrt((1-3c)(1+c))/2  for ALL i
    i.e., a 4-cycle saturated TF graph whose in-degree spectrum {l_i} has a FORBIDDEN GAP around 1/3!

  Runs 20 targeted waves (~10-14 min on L4 GPU + 12 CPU cores, atomic checkpoint every wave):
    - Track 4A (UNWEIGHTED x = 1/n Saturated Gap-Product Killer, n = 10..72):
        Directly minimizes max_i (l_i g_i - d_i^2) / d_i^2 on UNWEIGHTED 4-cycle saturated TF graphs
        seeded from bimodal P+/P- templates, resaturated Astra 40v/60v witnesses, and random saturated TF!
    - Track 4B (WEIGHTED Full-Support Bimodal-In-Degree Saturated Gap-Product Killer, n = 10..48):
        Uses WEIGHTED imbalance sum(x * |d - l|) >= 0.04 AND full support min(x) >= 1/(4n) during search,
        then polishes EVERY strong candidate with UNCONSTRAINED 512-start L4 GPU Adam on
        min_{x in Delta_n} max_i (l_i g_i - d_i^2) / d_i^2!
    - Track 4C (Split-Tight-Core Prime Saturated Rising & Tight-Rigidity Hunter, n = 11..24):
        Perturbs regular tight cores C_{10}^{1..3}, C_{13}^{1..4}, C_{16}^{1..5}, C_{19}^{1..6} via
        vertex-splitting + saturated rewiring AND mutates the 12v 0.992637 seed with deep SA chains,
        live-testing Unbalanced Tight Rigidity, Directed Coffee Drop (R - B <= 0), and Saturated Gap-Product!
"""

import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

import numpy as np
import torch
from scipy.optimize import linprog

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")


def is_tf(A):
    return int(((A @ A) * A.T).sum()) == 0


def is_saturated_tf(A):
    if not is_tf(A):
        return False
    n = len(A)
    G = 1 - np.eye(n, dtype=np.int64) - A - A.T
    return bool(np.all((A @ A > 0)[G == 1]))


def is_prime(A):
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


def greedy_saturate_tf(A, rng):
    B = A.copy()
    n = len(B)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if B[i, j] == 0 and B[j, i] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        u, v = (i, j) if rng.random() < 0.5 else (j, i)
        if (B[v] @ B[:, u]) == 0:
            B[u, v] = 1
        elif (B[u] @ B[:, v]) == 0:
            B[v, u] = 1
    return B


def make_circulant(n, shifts):
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for s in shifts:
            A[i, (i + s) % n] = 1
    return A


def make_bimodal_seed(n, rng):
    """Build a 4-cycle saturated TF graph biased toward bimodal in-degrees (P+ high l_i, P- low l_i)."""
    mode = int(rng.integers(0, 4))
    if mode == 0:
        # Biased 4-block blowup C_4[B0, B1, B2, B3] with unequal block sizes + random saturated cross-rewiring
        ks = rng.dirichlet([1.2, 2.5, 1.2, 2.5])
        sz = np.maximum(1, np.floor(ks * n).astype(int))
        while sz.sum() < n:
            sz[int(rng.integers(0, 4))] += 1
        while sz.sum() > n:
            idx = int(np.argmax(sz))
            if sz[idx] > 1:
                sz[idx] -= 1
        A = np.zeros((n, n), dtype=np.int64)
        offs = np.cumsum([0] + sz.tolist())
        for b in range(4):
            nb = (b + 1) % 4
            A[offs[b]:offs[b+1], offs[nb]:offs[nb+1]] = 1
        # Add transitive tournament inside alternating blocks to create sharp in-degree spread
        for b in (0, 2):
            for i in range(offs[b], offs[b+1]):
                for j in range(i + 1, offs[b+1]):
                    if rng.random() < 0.6:
                        A[i, j] = 1
        # Delete a few arcs and re-saturate randomly to break blowup symmetry
        arcs = np.argwhere(A == 1)
        if len(arcs) > 0:
            n_del = min(len(arcs), max(2, n // 3))
            for idx in rng.choice(len(arcs), size=n_del, replace=False):
                u, v = arcs[idx]
                A[u, v] = 0
        return greedy_saturate_tf(A, rng)
    elif mode == 1:
        # Asymmetric circulant / shifted C_{3k+1} with deleted arcs + biased re-saturation favoring high/low in-deg sets
        k = max(1, (n - 1) // 3)
        A = make_circulant(n, list(range(1, k + 1)))
        # Randomly remove 25% of arcs and re-saturate preferring arcs INTO P+ (first half)
        P_plus = set(range(n // 2))
        arcs = np.argwhere(A == 1)
        for idx in rng.choice(len(arcs), size=max(2, len(arcs) // 4), replace=False):
            u, v = arcs[idx]
            A[u, v] = 0
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i, j] == 0 and A[j, i] == 0]
        rng.shuffle(pairs)
        for i, j in pairs:
            # Prefer pointing INTO P_plus
            if (j in P_plus) and (i not in P_plus):
                order = [(i, j), (j, i)]
            elif (i in P_plus) and (j not in P_plus):
                order = [(j, i), (i, j)]
            else:
                order = [(i, j), (j, i)] if rng.random() < 0.5 else [(j, i), (i, j)]
            for u, v in order:
                if (A[v] @ A[:, u]) == 0:
                    A[u, v] = 1
                    break
        return A
    elif mode == 2:
        # Pure P+ / P- greedy saturation from empty graph
        A = np.zeros((n, n), dtype=np.int64)
        split = int(rng.integers(max(2, n // 4), max(3, (3 * n) // 4)))
        P_plus = set(range(split))
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if (j in P_plus) and (i not in P_plus):
                order = [(i, j), (j, i)] if rng.random() < 0.85 else [(j, i), (i, j)]
            elif (i in P_plus) and (j not in P_plus):
                order = [(j, i), (i, j)] if rng.random() < 0.85 else [(i, j), (j, i)]
            else:
                order = [(i, j), (j, i)] if rng.random() < 0.5 else [(j, i), (i, j)]
            for u, v in order:
                if (A[v] @ A[:, u]) == 0:
                    A[u, v] = 1
                    break
        return A
    else:
        # 5-cycle / 7-cycle asymmetric blowup + break
        base_n = 7 if n >= 14 else 4
        base = make_circulant(7, [1, 2]) if base_n == 7 else make_circulant(4, [1])
        ks = rng.dirichlet(np.ones(base_n) * 0.8)
        sz = np.maximum(1, np.floor(ks * n).astype(int))
        while sz.sum() < n:
            sz[int(rng.integers(0, base_n))] += 1
        while sz.sum() > n:
            idx = int(np.argmax(sz))
            if sz[idx] > 1:
                sz[idx] -= 1
        A = np.zeros((n, n), dtype=np.int64)
        offs = np.cumsum([0] + sz.tolist())
        for a in range(base_n):
            for b in range(base_n):
                if base[a, b]:
                    A[offs[a]:offs[a+1], offs[b]:offs[b+1]] = 1
        arcs = np.argwhere(A == 1)
        for idx in rng.choice(len(arcs), size=min(len(arcs), max(2, n // 4)), replace=False):
            u, v = arcs[idx]
            A[u, v] = 0
        return greedy_saturate_tf(A, rng)


def mutate_saturated_tf(A, rng, max_del=3):
    """Delete 1..max_del arcs (or swap/flip) and greedily re-saturate to a valid 4-cycle saturated TF graph."""
    n = len(A)
    B = A.copy()
    arcs = np.argwhere(B == 1)
    if len(arcs) == 0:
        return greedy_saturate_tf(B, rng)
    k = int(rng.integers(1, min(max_del, len(arcs)) + 1))
    chosen = rng.choice(len(arcs), size=k, replace=False)
    for idx in chosen:
        u, v = arcs[idx]
        B[u, v] = 0
        if rng.random() < 0.35 and (B[u] @ B[:, v]) == 0:
            B[v, u] = 1
    return greedy_saturate_tf(B, rng)


def unweighted_gp_score(A):
    """Exact unweighted x = 1/n gap-product score: max_i (l_i g_i - d_i^2) / max(d_i^2, 1/n^2)."""
    n = len(A)
    d = A.sum(axis=1).astype(np.float64)
    l = A.sum(axis=0).astype(np.float64)
    if np.any(d == 0):
        return 1e6, 0.0, 0.0
    g = (n - 1) - d - l
    rel = (l * g - d * d) / (d * d)
    max_rel = float(np.max(rel))
    imbal = float(np.mean(np.abs(d - l)) / n)
    # In-degree gap around (n - 1 - d)/2 normalized by n
    mid = 0.5 * ((n - 1) - d)
    min_gap = float(np.min(np.abs(l - mid)) / n)
    return max_rel, imbal, min_gap


def ct_game_value(A, t):
    n = len(A)
    C = np.eye(n, dtype=np.float64) + (2.0 + t) * A + (1.0 - t) * A.T
    c = np.zeros(n + 1, dtype=np.float64)
    c[n] = -1.0
    A_ub = np.hstack([-C, np.ones((n, 1), dtype=np.float64)])
    A_eq = np.ones((1, n + 1), dtype=np.float64)
    A_eq[0, n] = 0.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0.0, None)] * n + [(None, None)], method="highs")
    if not res.success:
        return None, None, None
    lam = float(res.x[n])
    x = np.maximum(res.x[:n], 0.0)
    x /= max(x.sum(), 1e-15)
    c_d = np.zeros(n + 1, dtype=np.float64)
    c_d[n] = 1.0
    A_ub_d = np.hstack([C.T, -np.ones((n, 1), dtype=np.float64)])
    res_d = linprog(c_d, A_ub=A_ub_d, b_ub=np.zeros(n), A_eq=A_eq, b_eq=[1.0],
                    bounds=[(0.0, None)] * n + [(None, None)], method="highs")
    if not res_d.success:
        return lam, x, None
    p = np.maximum(res_d.x[:n], 0.0)
    p /= max(p.sum(), 1e-15)
    return lam, x, p


def eval_coffee_drop_full(A):
    v1, _, _ = ct_game_value(A, 1.0)
    if v1 is None:
        return -1e9, None, None
    best_rmb = -1e9
    best_t = None
    best_v = v1
    for t in [0.05, 0.15, 0.25, 0.4, 0.6, 0.8]:
        vt, xt, pt = ct_game_value(A, t)
        if vt is None or pt is None:
            continue
        if vt > v1 + 1e-6:
            D = np.diag(xt)
            Q = np.diag(pt)
            E = 0.5 * (D @ A @ Q + Q @ A.T @ D)
            R = 3.0 * float(np.sum(E * A))
            B = float(np.sum(E * (A + A.T)))
            rmb = R - B
            if rmb > best_rmb:
                best_rmb = rmb
                best_t = t
                best_v = vt
    return best_rmb, best_t, best_v


def fast_weighted_gp_eval(A, rng, min_imbal_w=0.04, n_starts=6):
    """Fast CPU check of min_x max_i (l_i g_i - d_i^2)/d_i^2 with weighted imbal >= min_imbal_w & full support."""
    n = len(A)
    Af = A.astype(np.float64)
    Gf = 1.0 - np.eye(n, dtype=np.float64) - Af - Af.T
    best_val = 1e9
    best_x = None
    best_imbal_w = 0.0
    # Include uniform + game-opt x* + random Dirichlet starts
    starts = [np.ones(n) / n]
    lam, x0, _ = ct_game_value(A, 1.0)
    if x0 is not None and np.all(x0 > 1e-4):
        starts.append(x0)
    for _ in range(n_starts):
        starts.append(rng.dirichlet(np.ones(n) * 1.5))

    for x_init in starts:
        z = np.log(np.maximum(x_init, 1e-4))
        lr = 0.18
        for step in range(90):
            ez = np.exp(z - z.max())
            x = ez / ez.sum()
            d = Af @ x
            l = Af.T @ x
            g = Gf @ x
            if np.any(d < 1e-6):
                break
            rel = (l * g - d * d) / (d * d)
            mx = float(np.max(rel))
            imbal_w = float(np.sum(x * np.abs(d - l)))
            min_x = float(np.min(x))
            # Check raw (unpenalized) violation first!
            if mx < -1e-6:
                return mx, imbal_w, x
            if imbal_w >= min_imbal_w and min_x >= 0.25 / n:
                if mx < best_val:
                    best_val = mx
                    best_x = x.copy()
                    best_imbal_w = imbal_w
            # Smooth subgradient step on logsumexp(25 * rel) + mild penalties
            beta = 25.0
            w = np.exp(beta * (rel - mx))
            w /= w.sum()
            # d rel_i / d x = (g_i/d_i^2) A^T_i + (l_i/d_i^2) G_i - (2 l_i g_i / d_i^3) A_i
            c_l = w * (g / (d * d))
            c_g = w * (l / (d * d))
            c_d = w * (-2.0 * l * g / (d * d * d))
            grad_x = Af @ c_l + Gf @ c_g + Af.T @ c_d
            if imbal_w < min_imbal_w:
                sgn = np.sign(d - l)
                g_imb = np.abs(d - l) + Af.T @ (x * sgn) - Af @ (x * sgn)
                grad_x -= 4.0 * g_imb
            if min_x < 0.25 / n:
                low_mask = (x < 0.25 / n).astype(np.float64)
                grad_x -= 10.0 * low_mask
            # Softmax Jacobian: dz = x * (grad_x - x @ grad_x)
            grad_z = x * (grad_x - float(x @ grad_x))
            gn = float(np.linalg.norm(grad_z))
            if gn > 1e-12:
                z -= lr * grad_z / max(gn, 1.0)
            lr *= 0.985
    return best_val, best_imbal_w, best_x


def sa_worker_4a_unweighted(args):
    n, seed, steps = args
    rng = np.random.default_rng(seed)
    A = make_bimodal_seed(n, rng)
    best_rel, best_imb, best_gap = unweighted_gp_score(A)
    cur_rel = best_rel
    cur_imb = best_imb
    # Objective encourages small max_rel AND nontrivial imbal so we stay out of regular cores
    def obj(rel, imb):
        if rel < -1e-9:
            return rel * 100.0
        return rel + 0.5 * max(0.0, 0.03 - imb)

    cur_obj = obj(cur_rel, cur_imb)
    best_A = A.copy()
    best_obj = cur_obj
    best_raw_rel = cur_rel
    best_raw_A = A.copy()
    best_raw_imb = cur_imb

    for s in range(steps):
        T = 0.06 * ((0.0005 / 0.06) ** (s / max(1, steps - 1)))
        B = mutate_saturated_tf(A, rng, max_del=2 if n <= 24 else 4)
        rel, imb, gap = unweighted_gp_score(B)
        if rel < best_raw_rel and (imb >= 0.015 or rel < -1e-9):
            best_raw_rel = rel
            best_raw_A = B.copy()
            best_raw_imb = imb
        o = obj(rel, imb)
        if o < cur_obj or rng.random() < math.exp(min(0.0, (cur_obj - o) / max(T, 1e-9))):
            A = B
            cur_obj = o
            cur_rel = rel
            cur_imb = imb
            if o < best_obj:
                best_obj = o
                best_A = B.copy()
                best_rel = rel
                best_imb = imb
                best_gap = gap
        if best_raw_rel < -1e-9:
            break
    return {
        "n": n, "min_rel": round(best_raw_rel, 6), "imbal_w": round(best_raw_imb, 5),
        "A": best_raw_A.tolist(), "sat": is_saturated_tf(best_raw_A),
    }


def sa_worker_4b_weighted(args):
    n, seed, steps = args
    rng = np.random.default_rng(seed)
    A = make_bimodal_seed(n, rng)
    cur_rel, cur_imb, cur_x = fast_weighted_gp_eval(A, rng, min_imbal_w=0.04, n_starts=3)
    best_rel = cur_rel
    best_imb = cur_imb
    best_A = A.copy()
    best_x = cur_x if cur_x is not None else np.ones(n) / n

    for s in range(steps):
        T = 0.04 * ((0.0005 / 0.04) ** (s / max(1, steps - 1)))
        B = mutate_saturated_tf(A, rng, max_del=2 if n <= 24 else 3)
        rel, imb, x = fast_weighted_gp_eval(B, rng, min_imbal_w=0.04, n_starts=2)
        if rel < cur_rel or rng.random() < math.exp(min(0.0, (cur_rel - rel) / max(T, 1e-9))):
            A = B
            cur_rel = rel
            if rel < best_rel:
                best_rel = rel
                best_imb = imb
                best_A = B.copy()
                if x is not None:
                    best_x = x.copy()
        if best_rel < -1e-6:
            break
    return {
        "n": n, "min_rel": round(float(best_rel), 6), "imbal_w": round(float(best_imb), 5),
        "A": best_A.tolist(), "x": best_x.tolist(), "sat": is_saturated_tf(best_A),
    }


def split_core_seed(n, rng):
    """Create a prime, 4-cycle saturated, near-tight irregular seed by splitting vertices of C_{3k+1}^{1..k}."""
    # Find largest m = 3k + 1 <= n
    k = max(1, (n - 1) // 3)
    m = 3 * k + 1
    if m == n and k >= 2:
        m = 3 * (k - 1) + 1
        k = k - 1
    base = make_circulant(m, list(range(1, k + 1)))
    # Expand from m to n by cloning random vertices with an internal arc + random perturbations
    A = base.copy()
    while len(A) < n:
        cur = len(A)
        v = int(rng.integers(0, cur))
        B = np.zeros((cur + 1, cur + 1), dtype=np.int64)
        B[:cur, :cur] = A
        B[cur, :cur] = A[v, :]
        B[:cur, cur] = A[:, v]
        # Add internal arc v -> cur (keeps TF!)
        B[v, cur] = 1
        # Delete 1-2 incident arcs to break modular symmetry and re-saturate
        inc = [(cur, j) for j in range(cur) if B[cur, j] == 1] + [(j, cur) for j in range(cur) if B[j, cur] == 1]
        if inc:
            for idx in rng.choice(len(inc), size=min(2, len(inc)), replace=False):
                u, w = inc[idx]
                B[u, w] = 0
        A = greedy_saturate_tf(B, rng)
    return A


def sa_worker_4c_prime_rising(args):
    n, seed, steps, seed_mats = args
    rng = np.random.default_rng(seed)
    if seed_mats and rng.random() < 0.55:
        base = np.array(seed_mats[int(rng.integers(0, len(seed_mats)))], dtype=np.int64)
        m = len(base)
        if m == n:
            A = mutate_saturated_tf(base, rng, max_del=2)
        elif m < n:
            A = base.copy()
            while len(A) < n:
                cur = len(A)
                v = int(rng.integers(0, cur))
                B = np.zeros((cur + 1, cur + 1), dtype=np.int64)
                B[:cur, :cur] = A
                B[cur, :cur] = A[v, :]
                B[:cur, cur] = A[:, v]
                B[v, cur] = 1
                A = mutate_saturated_tf(B, rng, max_del=2)
        else:
            idx = sorted(rng.choice(m, size=n, replace=False).tolist())
            A = greedy_saturate_tf(base[np.ix_(idx, idx)], rng)
    else:
        A = split_core_seed(n, rng)

    def eval_graph(M):
        lam, x, p = ct_game_value(M, 1.0)
        if lam is None or x is None:
            return -1e9, None
        dx = M @ x
        lx = M.T @ x
        imbal_w = float(np.sum(x * np.abs(dx - lx)))
        supp = int(np.sum(x > 1e-4))
        # Score prioritizes lam -> 1 with genuine weighted imbalance and full support
        sc = lam - 0.15 * max(0.0, 0.015 - imbal_w) - 0.05 * max(0, n - supp) / n
        return sc, (lam, x, imbal_w, supp)

    cur_sc, cur_info = eval_graph(A)
    best_sat_prime = None
    best_tight_unbal = None
    best_lam = -1.0

    for s in range(steps):
        T = 0.02 * ((0.0002 / 0.02) ** (s / max(1, steps - 1)))
        B = mutate_saturated_tf(A, rng, max_del=2)
        sc, info = eval_graph(B)
        if info is None:
            continue
        lam, x, imbal_w, supp = info
        if lam >= 0.9999 and imbal_w > 1e-4:
            best_tight_unbal = {
                "n": n, "lam": round(lam, 6), "imbal_w": round(imbal_w, 5),
                "A": B.tolist(), "x": x.tolist(), "prime": is_prime(B),
            }
        if supp == n and imbal_w >= 0.008 and lam > best_lam:
            if is_prime(B):
                best_lam = lam
                d_in = B.T @ x
                var_din = float(np.sum(x * (d_in - float(x @ d_in)) ** 2))
                tt = int(((B @ B) * B).sum())
                rmb, rt, rv = eval_coffee_drop_full(B) if n <= 18 else (-1e9, None, None)
                best_sat_prime = {
                    "n": n, "lam": round(lam, 6), "imbal_w": round(imbal_w, 5),
                    "tt": tt, "var_din_x": round(var_din, 6),
                    "coffee_drop_max_RmB": round(rmb, 6) if rt is not None else None,
                    "rising_best_t": rt, "rising_best_v": round(rv, 5) if rv is not None else None,
                    "A": B.tolist(), "x": x.tolist(),
                }
        if sc > cur_sc or rng.random() < math.exp(min(0.0, (sc - cur_sc) / max(T, 1e-9))):
            A = B
            cur_sc = sc

    return {"best_sat_prime": best_sat_prime, "best_tight_unbal": best_tight_unbal}


def gpu_unconstrained_gp_polish(mats, device, batch_starts=512, steps=600):
    """
    UNCONSTRAINED L4 GPU polish on min_{x in Delta_n} max_i (l_i g_i - d_i^2)/d_i^2
    AND constrained weighted-imbal polish (sum(x*|d-l|) >= 0.04, min(x) >= 1/(4n)).
    Returns list of dicts with both unconstrained & full-support-imbal results!
    """
    results = []
    for A_np in mats:
        n = len(A_np)
        A = torch.tensor(A_np, dtype=torch.float32, device=device)
        AT = A.T
        G = 1.0 - torch.eye(n, dtype=torch.float32, device=device) - A - AT

        # Half starts unconstrained (pure killer), half starts with full-support weighted-imbal escape
        half = batch_starts // 2
        z = torch.randn((batch_starts, n), device=device, dtype=torch.float32) * 0.8
        z[0] = 0.0  # exact uniform start!
        z.requires_grad_(True)
        opt = torch.optim.Adam([z], lr=0.06)

        best_raw = 1e9
        best_raw_x = None
        best_raw_imb = 0.0
        best_fs = 1e9
        best_fs_x = None
        best_fs_imb = 0.0

        for step in range(steps):
            opt.zero_grad()
            x = torch.softmax(z, dim=-1)  # (B, n)
            d = x @ AT
            l = x @ A
            g = x @ G
            d_safe = torch.clamp(d, min=1e-5)
            rel = (l * g - d * d) / (d_safe * d_safe)
            # Penalize dead out-degree vertices cleanly
            dead_pen = torch.relu(1e-4 - d).sum(dim=-1) * 1e4
            beta = 15.0 + 45.0 * (step / max(1, steps - 1))
            smooth_max = (1.0 / beta) * torch.logsumexp(beta * rel, dim=-1) + dead_pen

            imbal_w = (x * torch.abs(d - l)).sum(dim=-1)
            min_x = x.min(dim=-1).values
            # Constrained half (second half) enforces weighted imbal >= 0.04 & full support
            pen_fs = torch.zeros_like(smooth_max)
            pen_fs[half:] = 3.0 * torch.relu(0.04 - imbal_w[half:]) + 8.0 * torch.relu(0.25 / n - min_x[half:])
            loss = (smooth_max + pen_fs).sum()
            loss.backward()
            opt.step()

            if step % 25 == 0 or step == steps - 1:
                with torch.no_grad():
                    x_ev = torch.softmax(z, dim=-1)
                    d_ev = x_ev @ AT
                    l_ev = x_ev @ A
                    g_ev = x_ev @ G
                    ok_d = (d_ev.min(dim=-1).values > 1e-5)
                    rel_ev = (l_ev * g_ev - d_ev * d_ev) / torch.clamp(d_ev * d_ev, min=1e-10)
                    mx_ev = rel_ev.max(dim=-1).values
                    imb_ev = (x_ev * torch.abs(d_ev - l_ev)).sum(dim=-1)
                    minx_ev = x_ev.min(dim=-1).values

                    # Pure unconstrained (only requiring nonzero weighted imbal >= 0.01 so not regular C_4)
                    mask_raw = ok_d & ((mx_ev < -1e-6) | (imb_ev >= 0.01))
                    if mask_raw.any():
                        vals = torch.where(mask_raw, mx_ev, torch.full_like(mx_ev, 1e9))
                        idx = int(torch.argmin(vals).item())
                        v = float(vals[idx].item())
                        if v < best_raw:
                            best_raw = v
                            best_raw_x = x_ev[idx].cpu().numpy()
                            best_raw_imb = float(imb_ev[idx].item())

                    mask_fs = ok_d & (imb_ev >= 0.04) & (minx_ev >= 0.25 / n)
                    if mask_fs.any():
                        vals_fs = torch.where(mask_fs, mx_ev, torch.full_like(mx_ev, 1e9))
                        idx_fs = int(torch.argmin(vals_fs).item())
                        v_fs = float(vals_fs[idx_fs].item())
                        if v_fs < best_fs:
                            best_fs = v_fs
                            best_fs_x = x_ev[idx_fs].cpu().numpy()
                            best_fs_imb = float(imb_ev[idx_fs].item())

        # Exact float64 audit of best_raw_x and best_fs_x
        def exact_f64(xv):
            if xv is None:
                return 1e9, 0.0, 0.0
            xv = xv.astype(np.float64)
            xv = np.maximum(xv, 0.0)
            xv /= xv.sum()
            dv = A_np @ xv
            lv = A_np.T @ xv
            gv = (1 - np.eye(n, dtype=np.int64) - A_np - A_np.T) @ xv
            if np.any(dv <= 1e-9):
                return 1e9, 0.0, 0.0
            rv = float(np.max((lv * gv - dv * dv) / (dv * dv)))
            iv = float(np.sum(xv * np.abs(dv - lv)))
            mx = float(np.min(xv))
            return rv, iv, mx

        r_raw, i_raw, mx_raw = exact_f64(best_raw_x)
        r_fs, i_fs, mx_fs = exact_f64(best_fs_x)
        results.append({
            "raw_rel": r_raw, "raw_imbal_w": i_raw, "raw_min_x": mx_raw,
            "raw_x": best_raw_x.tolist() if best_raw_x is not None else None,
            "fs_rel": r_fs, "fs_imbal_w": i_fs, "fs_min_x": mx_fs,
            "fs_x": best_fs_x.tolist() if best_fs_x is not None else None,
        })
    return results


def save_p4(state, elapsed):
    with open("/content/attack2_p4_checkpoint.json.tmp", "w") as f:
        json.dump(state, f, indent=2)
    os.replace("/content/attack2_p4_checkpoint.json.tmp", "/content/attack2_p4_checkpoint.json")
    lines = [
        "# Attack 2 Phase 4 Status — Bimodal-In-Degree Saturated Gap-Product & Split-Core Rising Strike",
        f"- Elapsed: `{elapsed:.1f}s` (`{elapsed/60:.1f}m`) | Waves: `{state['waves_completed']}/20`",
        f"- **Best UNWEIGHTED (`x=1/n`) irregular saturated gap-product:** `{state['best_unweighted_gp']['min_rel']:+.6f}` (n={state['best_unweighted_gp']['n']}, imbal_w={state['best_unweighted_gp']['imbal_w']}, src={state['best_unweighted_gp']['source']})",
        f"- **Best WEIGHTED FULL-SUPPORT (`imbal_w>=0.04, min_x>=1/(4n)`) saturated gap-product:** `{state['best_fs_gp']['min_rel']:+.6f}` (n={state['best_fs_gp']['n']}, imbal_w={state['best_fs_gp']['imbal_w']}, min_x={state['best_fs_gp']['min_x']}, src={state['best_fs_gp']['source']})",
        f"- **Best UNCONSTRAINED (`imbal_w>=0.01`) saturated gap-product:** `{state['best_raw_gp']['min_rel']:+.6f}` (n={state['best_raw_gp']['n']}, imbal_w={state['best_raw_gp']['imbal_w']}, min_x={state['best_raw_gp']['min_x']}, src={state['best_raw_gp']['source']})",
        f"- **Unbalanced tight TF hits (`lam>=0.9999, imbal_w>1e-4`):** `{len(state['unbalanced_tight_hits'])}`",
        f"- **Worst Prime Saturated Rising Directed Coffee Drop (`max R - B`):** `{state['worst_coffee_drop_RmB']}`",
        "",
        "## Top PRIME SATURATED Irregular Extremizers (Phase 4)",
        "| n | v(I+3A) | imbal_w | TT | Var(d^-) | rising v(C_t) | Coffee Drop R-B |",
        "|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in state["top_sat_prime"][:15]:
        rt = f"`{r['rising_best_v']}@{r['rising_best_t']}`" if r.get("rising_best_t") is not None else "—"
        cd = f"`{r['coffee_drop_max_RmB']:+.6f}`" if r.get("coffee_drop_max_RmB") is not None else "—"
        lines.append(f"| {r['n']} | `{r['lam']:.6f}` | `{r['imbal_w']:.5f}` | {r['tt']} | `{r['var_din_x']:.5f}` | {rt} | {cd} |")
    with open("/content/attack2_p4_status.md", "w") as f:
        f.write("\n".join(lines) + "\n")


def main():
    t0 = time.time()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    n_workers = min(12, os.cpu_count() or 4)
    print(f"ATTACK 2 PHASE 4 STARTING on {device}, cpus={n_workers}...", flush=True)

    # Load Phase 3 prime seeds if present
    top_sat_prime = []
    worst_cd = None
    if os.path.exists("/content/attack2_p3_checkpoint.json"):
        p3 = json.load(open("/content/attack2_p3_checkpoint.json"))
        for r in p3.get("top_sat_prime", [])[:15]:
            A = np.array(r["A"], dtype=np.int64)
            x = np.array(r["x"], dtype=np.float64)
            imbal_w = float(np.sum(x * np.abs(A @ x - A.T @ x)))
            item = {
                "n": r["n"], "lam": r["lam"], "imbal_w": round(imbal_w, 5),
                "tt": r["tt"], "var_din_x": r.get("var_din_x", 0.0),
                "coffee_drop_max_RmB": r.get("coffee_drop_max_RmB"),
                "rising_best_t": r.get("rising_best_t"), "rising_best_v": r.get("rising_best_v"),
                "A": r["A"], "x": r["x"],
            }
            top_sat_prime.append(item)
            if item["coffee_drop_max_RmB"] is not None:
                if worst_cd is None or item["coffee_drop_max_RmB"] > worst_cd:
                    worst_cd = item["coffee_drop_max_RmB"]

    state = {
        "waves_completed": 0,
        "best_unweighted_gp": {"min_rel": 1e9, "n": None, "imbal_w": None, "source": None},
        "best_fs_gp": {"min_rel": 1e9, "n": None, "imbal_w": None, "min_x": None, "source": None},
        "best_raw_gp": {"min_rel": 1e9, "n": None, "imbal_w": None, "min_x": None, "source": None},
        "unbalanced_tight_hits": [],
        "worst_coffee_drop_RmB": worst_cd,
        "top_sat_prime": top_sat_prime,
        "wave_history": [],
    }
    seen_sp = {(r["n"], r["lam"], r["imbal_w"]) for r in top_sat_prime}

    for wave in range(1, 21):
        tw = time.time()
        print("=" * 78, flush=True)
        print(f"PHASE-4 WAVE {wave}/20 (elapsed {(tw-t0)/60:.1f}m)", flush=True)
        print("=" * 78, flush=True)

        # 4A: Unweighted x = 1/n Saturated Gap-Product Killer (n = 10..72)
        ns_4a = [10, 12, 15, 18, 21, 24, 30, 36, 42, 48, 60, 72]
        jobs_4a = [(n, 900000 * wave + n * 37 + i, 1200 if n <= 24 else 650) for i, n in enumerate(ns_4a)]
        res_4a = []
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_4a_unweighted, j) for j in jobs_4a]):
                r = fut.result()
                res_4a.append(r)
                if r["min_rel"] < state["best_unweighted_gp"]["min_rel"]:
                    state["best_unweighted_gp"] = {
                        "min_rel": r["min_rel"], "n": r["n"], "imbal_w": r["imbal_w"],
                        "source": f"p4_w{wave}:4A_n{r['n']}", "A": r["A"],
                    }
                    if r["min_rel"] < -1e-6:
                        print(f"  >>> UNWEIGHTED SATURATED GAP-PRODUCT VIOLATION!! n={r['n']} rel={r['min_rel']:+.6f}", flush=True)

        # 4B: Weighted Full-Support Bimodal-In-Degree Killer (n = 10..40) + L4 GPU 512-start polish
        ns_4b = [10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 36, 40]
        jobs_4b = [(n, 950000 * wave + n * 53 + i, 260 if n <= 20 else 140) for i, n in enumerate(ns_4b)]
        res_4b = []
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_4b_weighted, j) for j in jobs_4b]):
                res_4b.append(fut.result())

        # Polish top-4 from 4A (weighted!) + top-4 from 4B on L4 GPU (512 starts x 600 Adam steps)
        res_4a.sort(key=lambda r: r["min_rel"])
        res_4b.sort(key=lambda r: r["min_rel"])
        polish_cands = [(f"4A_n{r['n']}", np.array(r["A"], np.int64)) for r in res_4a[:4]] + \
                       [(f"4B_n{r['n']}", np.array(r["A"], np.int64)) for r in res_4b[:4]]
        pol_out = gpu_unconstrained_gp_polish([m for _, m in polish_cands], device, batch_starts=512, steps=600)
        for (tag, mat), po in zip(polish_cands, pol_out):
            if po["fs_rel"] < state["best_fs_gp"]["min_rel"]:
                state["best_fs_gp"] = {
                    "min_rel": round(po["fs_rel"], 6), "n": len(mat),
                    "imbal_w": round(po["fs_imbal_w"], 5), "min_x": round(po["fs_min_x"], 5),
                    "source": f"p4_w{wave}:{tag}", "A": mat.tolist(), "x": po["fs_x"],
                }
            if po["raw_rel"] < state["best_raw_gp"]["min_rel"]:
                state["best_raw_gp"] = {
                    "min_rel": round(po["raw_rel"], 6), "n": len(mat),
                    "imbal_w": round(po["raw_imbal_w"], 5), "min_x": round(po["raw_min_x"], 5),
                    "source": f"p4_w{wave}:{tag}", "A": mat.tolist(), "x": po["raw_x"],
                }
                if po["raw_rel"] < -1e-6:
                    print(f"  >>> WEIGHTED SATURATED GAP-PRODUCT VIOLATION!! n={len(mat)} rel={po['raw_rel']:+.6f} imbal_w={po['raw_imbal_w']:.5f}", flush=True)

        # 4C: Split-Core Prime Saturated Rising & Unbalanced Tight Hunter (n = 11..22)
        seed_mats = [r["A"] for r in state["top_sat_prime"][:8]]
        ns_4c = [11, 12, 13, 14, 14, 15, 16, 17, 18, 19, 20, 22]
        jobs_4c = [(n, 990000 * wave + n * 61 + i, 1200 if n <= 16 else 700, seed_mats) for i, n in enumerate(ns_4c)]
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_4c_prime_rising, j) for j in jobs_4c]):
                r = fut.result()
                if r["best_tight_unbal"] is not None:
                    state["unbalanced_tight_hits"].append(r["best_tight_unbal"])
                    print(f"  >>> UNBALANCED TIGHT HIT!! n={r['best_tight_unbal']['n']} lam={r['best_tight_unbal']['lam']} imbal_w={r['best_tight_unbal']['imbal_w']}", flush=True)
                bp = r["best_sat_prime"]
                if bp is not None:
                    if bp["coffee_drop_max_RmB"] is not None:
                        if state["worst_coffee_drop_RmB"] is None or bp["coffee_drop_max_RmB"] > state["worst_coffee_drop_RmB"]:
                            state["worst_coffee_drop_RmB"] = bp["coffee_drop_max_RmB"]
                        if bp["coffee_drop_max_RmB"] > 1e-6:
                            print(f"  >>> DIRECTED COFFEE DROP VIOLATION!! n={bp['n']} lam={bp['lam']} R-B={bp['coffee_drop_max_RmB']:+.6f}", flush=True)
                    k = (bp["n"], bp["lam"], bp["imbal_w"])
                    if k not in seen_sp:
                        seen_sp.add(k)
                        state["top_sat_prime"].append(bp)
        state["top_sat_prime"].sort(key=lambda z: -z["lam"])
        state["top_sat_prime"] = state["top_sat_prime"][:35]

        state["waves_completed"] = wave
        state["wave_history"].append({
            "wave": wave, "sec": round(time.time() - tw, 1),
            "unw_gp": state["best_unweighted_gp"]["min_rel"],
            "fs_gp": state["best_fs_gp"]["min_rel"],
            "raw_gp": state["best_raw_gp"]["min_rel"],
            "best_sat_lam": state["top_sat_prime"][0]["lam"] if state["top_sat_prime"] else None,
            "worst_cd": state["worst_coffee_drop_RmB"],
            "tight_unbal": len(state["unbalanced_tight_hits"]),
        })
        save_p4(state, time.time() - t0)
        print(
            f"  [W{wave}/20] unw_gp={state['best_unweighted_gp']['min_rel']:+.6f} | "
            f"fs_gp={state['best_fs_gp']['min_rel']:+.6f} | raw_gp={state['best_raw_gp']['min_rel']:+.6f} | "
            f"best_sat_lam={state['top_sat_prime'][0]['lam']:.6f} | worst_CD={state['worst_coffee_drop_RmB']} | "
            f"tight_unbal={len(state['unbalanced_tight_hits'])} ({time.time()-tw:.1f}s)\n",
            flush=True,
        )

    print(f"ATTACK 2 PHASE 4 COMPLETE in {(time.time()-t0)/60:.1f}m!", flush=True)


if __name__ == "__main__":
    main()
