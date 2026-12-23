#!/usr/bin/env python3
"""
ATTACK 2 — PHASE 3 (DEEP L4 GPU + 12-CORE EXTREMIZER, COFFEE-DROP & SATURATED GAP-PRODUCT STRIKE):
  Seeded directly from Phase-2's record-breaking PRIME SATURATED irregular TF graphs
  (12v 0.99362 rising / 0.99264 at t=1, 9v 0.98032, 10v 0.95955, 8v 0.95362 rising):

  Runs 25 deep waves (~35-45 min on L4 GPU + 12 CPU cores, atomic checkpoint every wave):
    - Track 3A (Prime Saturated Irregular Rising & Unbalanced Tight Hunter, n = 10..28):
        Grows & mutates prime saturated irregular graphs pushing v(I+3A) & rising v(C_t) -> 1.000,
        live-testing EVERY record-breaker on:
          (i) Unbalanced tight rigidity (lam >= 0.9999, imbal > 1e-4),
         (ii) Astra #3 Directed Coffee Drop (R - B <= 0 on rising branches!),
        (iii) Saturated Gap-Product (d_i^2 <= l_i g_i under 256-start L4 GPU Adam!),
         (iv) Exact subgraph density moments (Var(d^-), TT density, 4-cycle density) for direct
              comparison against VM #1's n = 6 Flag-Algebra SDP optimum!
    - Track 3B (Dedicated Broken-Join / Twisted-Circulant Saturated Gap-Product Killer, n = 10..60):
        Specifically tries to BREAK d_i^2 <= l_i g_i on saturated TF graphs (both strict-irregular
        imbal >= 0.03 and unrestricted) using 12-core SA + 256-start L4 GPU weight polishing!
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
    if not is_tf(A): return False
    n = len(A)
    G = 1 - np.eye(n, dtype=np.int64) - A - A.T
    return bool(np.all((A @ A > 0)[G == 1]))


def is_prime(A):
    n = len(A)
    if n <= 2: return True
    for i in range(n):
        for j in range(i + 1, n):
            mod = {i, j}
            changed = True
            while changed and len(mod) < n:
                changed = False
                for k in range(n):
                    if k in mod: continue
                    if len({int(A[u, k]) for u in mod}) > 1 or len({int(A[k, u]) for u in mod}) > 1:
                        mod.add(k); changed = True
            if len(mod) < n: return False
    return True


def greedy_saturate_tf(A, rng):
    B = A.copy(); n = len(B)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if B[i, j] == 0 and B[j, i] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        u, v = (i, j) if rng.random() < 0.5 else (j, i)
        if (B[v] @ B[:, u]) == 0: B[u, v] = 1
        elif (B[u] @ B[:, v]) == 0: B[v, u] = 1
    return B


def ct_game_value(A, t):
    n = len(A)
    C = np.eye(n, dtype=np.float64) + (2.0 + t) * A + (1.0 - t) * A.T
    c = np.zeros(n + 1, dtype=np.float64); c[n] = -1.0
    A_ub = np.hstack([-C, np.ones((n, 1), dtype=np.float64)])
    A_eq = np.ones((1, n + 1), dtype=np.float64); A_eq[0, n] = 0.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0.0, None)] * n + [(None, None)], method="highs")
    if not res.success: return None, None, None
    lam = float(res.x[n])
    x = np.maximum(res.x[:n], 0.0); x /= x.sum()
    p = np.maximum(-res.ineqlin.marginals, 0.0)
    if p.sum() > 0:
        p /= p.sum()
    else:
        c2 = np.zeros(n + 1, dtype=np.float64); c2[n] = 1.0
        A2 = np.hstack([C.T, -np.ones((n, 1), dtype=np.float64)])
        r2 = linprog(c2, A_ub=A2, b_ub=np.zeros(n), A_eq=A_eq, b_eq=[1.0],
                     bounds=[(0.0, None)] * n + [(None, None)], method="highs")
        p = np.maximum(r2.x[:n], 0.0); p /= p.sum()
    return lam, x, p


def solve_RA_poly(A, x, y, z):
    """Exact polynomial-size LP for Astra #3 R_A(x, y; z) with all incoming Hall cuts."""
    n = len(A)
    G = 1 - np.eye(n, dtype=np.int64) - A - A.T
    arcs = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    gaps = [(i, k) for i in range(n) for k in range(n) if G[i, k] == 1]
    arc_idx = {e: idx for idx, e in enumerate(arcs)}
    gap_idx = {g: idx for idx, g in enumerate(gaps)}
    mE, mG = len(arcs), len(gaps)
    # Flow variables f[s, i, h] for (i->s) in A, h in G_s \cap I_i (i.e. G[s,h]=1 and A[h,i]=1)
    flows = []
    for s in range(n):
        for i in range(n):
            if A[i, s] == 1:
                for h in range(n):
                    if G[s, h] == 1 and A[h, i] == 1:
                        flows.append((s, i, h))
    mF = len(flows)
    # Vars: [P (mE), Q (mE), U* (mG), V* (mG), F (mF)]
    nvars = 2 * mE + 2 * mG + mF
    c = np.zeros(nvars, dtype=np.float64)
    # Maximize sum_k z_k [ sum_{j in O_k} x_j P_{kj} - sum_{i in G_k} y_i (U*_{ki} + V*_{ik}) ]
    for idx, (k, j) in enumerate(arcs):
        c[idx] = -z[k] * x[j]
    for idx, (k, i) in enumerate(gaps):
        c[2 * mE + idx] = z[k] * y[i]
        c[2 * mE + mG + gap_idx[(i, k)]] += z[k] * y[i]

    ub_r, ub_c, ub_v, ub_b = [], [], [], []
    row = 0
    # P_{ij} <= U*_{ik} and Q_{ij} <= V*_{ik} for j in O_i \cap I_k, k in G_i
    for i, k in gaps:
        gi = gap_idx[(i, k)]
        for j in range(n):
            if A[i, j] == 1 and A[j, k] == 1:
                ei = arc_idx[(i, j)]
                ub_r += [row, row]; ub_c += [ei, 2 * mE + gi]; ub_v += [1.0, -1.0]; ub_b.append(0.0); row += 1
                ub_r += [row, row]; ub_c += [mE + ei, 2 * mE + mG + gi]; ub_v += [1.0, -1.0]; ub_b.append(0.0); row += 1
    # U*_{ik} + V*_{ki} <= 1
    for i, k in gaps:
        ub_r += [row, row]; ub_c += [2 * mE + gap_idx[(i, k)], 2 * mE + mG + gap_idx[(k, i)]]; ub_v += [1.0, 1.0]; ub_b.append(1.0); row += 1
    # Capacity per (s, h) in G: sum_i f[s, i, h] <= x_h
    sh_map = {}
    for f_i, (s, i, h) in enumerate(flows):
        sh_map.setdefault((s, h), []).append(f_i)
    for (s, h), flist in sh_map.items():
        for f_i in flist:
            ub_r.append(row); ub_c.append(2 * mE + 2 * mG + f_i); ub_v.append(1.0)
        ub_b.append(float(x[h])); row += 1

    # Equality/demand per arc (i -> s): y_i (1 - Q_{is}) <= sum_h f[s, i, h] -> -y_i Q_{is} - sum_h f <= -y_i
    si_map = {}
    for f_i, (s, i, h) in enumerate(flows):
        si_map.setdefault((i, s), []).append(f_i)
    for i, s in arcs:
        ei = arc_idx[(i, s)]
        ub_r.append(row); ub_c.append(mE + ei); ub_v.append(-float(y[i]))
        for f_i in si_map.get((i, s), []):
            ub_r.append(row); ub_c.append(2 * mE + 2 * mG + f_i); ub_v.append(-1.0)
        ub_b.append(-float(y[i])); row += 1

    import scipy.sparse as sp
    A_ub = sp.csc_matrix((ub_v, (ub_r, ub_c)), shape=(row, nvars))
    bounds = [(0.0, 1.0)] * (2 * mE + 2 * mG) + [(0.0, None)] * mF
    res = linprog(c, A_ub=A_ub, b_ub=np.array(ub_b), bounds=bounds, method="highs")
    if not res.success:
        return None
    return float(-res.fun)


def eval_coffee_drop_full(A):
    """Test Astra #3 Directed Coffee Drop R - B across rising t in [0.05..1.0]."""
    n = len(A)
    best_rmb = -1e9
    best_t = None
    best_v = None
    for t in (0.05, 0.15, 0.25, 0.50, 0.75, 1.0):
        v, xt, pt = ct_game_value(A, t)
        if v is None or np.min(xt) < 1e-6 or np.min(pt) < 1e-6:
            continue
        sl = float(pt @ (A - A.T) @ xt)
        if sl > 1e-7:
            RA = solve_RA_poly(A, xt, pt, pt)
            RAT = solve_RA_poly(A.T, pt, xt, xt)
            if RA is not None and RAT is not None:
                R = 0.5 * (RA + RAT)
                B = (1.0 - t) * sl / 3.0 + float(np.sum((pt - xt) ** 2)) / 6.0
                rmb = R - B
                if rmb > best_rmb:
                    best_rmb = rmb; best_t = t; best_v = v
    return best_rmb, best_t, best_v


def gpu_min_gap_product_256(A_list, device, batch_starts=256, steps=500, min_imbal=0.0):
    results = []
    for A in A_list:
        n = len(A)
        G = 1 - np.eye(n, dtype=np.int64) - A - A.T
        A_t = torch.tensor(A, dtype=torch.float64, device=device)
        G_t = torch.tensor(G, dtype=torch.float64, device=device)
        logits = torch.randn(batch_starts, n, dtype=torch.float64, device=device) * 2.4
        logits[0].zero_()
        logits.requires_grad_(True)
        opt = torch.optim.Adam([logits], lr=0.11)
        for step in range(steps):
            opt.zero_grad()
            X = torch.softmax(logits, dim=1)
            D = X @ A_t.T + 1e-12; L = X @ A_t + 1e-12; Gv = X @ G_t.T + 1e-12
            ratio = torch.log((L * Gv) / (D * D))
            beta = 10.0 + 90.0 * (step / steps)
            loss = (torch.logsumexp(beta * ratio, dim=1) / beta).sum()
            if min_imbal > 0:
                loss = loss + 25.0 * torch.relu(min_imbal - (L - D).abs().sum(dim=1)).sum()
            loss.backward(); opt.step()
        with torch.no_grad():
            X = torch.softmax(logits, dim=1)
            D = X @ A_t.T; L = X @ A_t; Gv = X @ G_t.T
            imbal = (L - D).abs().sum(dim=1)
            ok = (D.min(dim=1).values > 1e-9) & (imbal >= min_imbal - 1e-6)
            if ok.any():
                Xm = X[ok]; Dm = D[ok]; Lm = L[ok]; Gm = Gv[ok]
                rel = (Lm * Gm - Dm * Dm) / (Dm * Dm)
                max_rel = rel.max(dim=1).values
                idx = int(torch.argmin(max_rel).item())
                bx = Xm[idx].cpu().numpy(); bx /= bx.sum()
                results.append((float(max_rel[idx].item()), float(imbal[ok][idx].item()), bx))
            else:
                results.append((1e9, 0.0, np.ones(n) / n))
    return results


def extend_prime_seed(A0, target_n, rng):
    A = A0.copy()
    while len(A) < target_n:
        m = len(A)
        B = np.zeros((m + 1, m + 1), dtype=np.int64)
        B[:m, :m] = A
        k_out = int(rng.integers(max(1, m // 4), max(2, m // 2 + 1)))
        S = set(int(z) for z in rng.choice(m, size=k_out, replace=False))
        forbid = set(S)
        for u in S: forbid.update(int(w) for w in np.flatnonzero(A[u]))
        legal_in = [u for u in range(m) if u not in forbid]
        for u in S: B[m, u] = 1
        for u in legal_in:
            if rng.random() < 0.8: B[u, m] = 1
        A = greedy_saturate_tf(B, rng)
    return A


def sa_worker_3a_prime_sat(args):
    """Hunt for prime saturated irregular TF graphs pushing v(I+3A) -> 1.000 (and rising v(C_t) -> 1.000)!"""
    n, seed, steps, seed_mats = args
    rng = np.random.default_rng(seed)
    base = np.array(seed_mats[int(rng.integers(len(seed_mats)))], dtype=np.int64)
    if len(base) == n:
        A = base.copy()
        # Apply 1-2 random TF moves to diversify
        for _ in range(2):
            i, j = rng.choice(n, size=2, replace=False)
            if A[i, j]: A[i, j] = 0
            A = greedy_saturate_tf(A, rng)
    elif len(base) < n:
        A = extend_prime_seed(base, n, rng)
    else:
        # Shrink by deleting random vertices then resaturate
        keep = sorted(rng.choice(len(base), size=n, replace=False))
        A = greedy_saturate_tf(base[np.ix_(keep, keep)], rng)

    best_sat_prime = None
    best_tight_unbal = None

    def eval_eq(M):
        if not is_tf(M): return -1e9, None
        C = np.eye(n, dtype=np.float64) + 3.0 * M.astype(np.float64)
        try: invC = np.linalg.inv(C)
        except np.linalg.LinAlgError: return -1e9, None
        xr = invC.sum(axis=1); pr = invC.sum(axis=0); sx = float(xr.sum())
        if sx <= 1e-6: return -1e9, None
        lam = 1.0 / sx; x = xr * lam; p = pr * lam
        min_xp = float(min(np.min(x), np.min(p)))
        d = M @ x; l = M.T @ x
        imbal = float(np.linalg.norm(l - d, 1))
        irreg = float(np.linalg.norm(p - x, 1))
        if min_xp > 1e-6:
            sat_b = 0.02 if is_saturated_tf(M) else 0.0
            sc = lam + sat_b + 0.04 * min(imbal, 0.25)
        else:
            neg = float(np.sum(np.maximum(-x, 0.0)) + np.sum(np.maximum(-p, 0.0)))
            sc = min(lam, 1.0) - 6.0 * neg
        return sc, (lam, min_xp, imbal, irreg, x, p)

    cur_sc, cur_info = eval_eq(A)
    for step in range(steps):
        B = A.copy()
        n_moves = 1 if rng.random() < 0.75 else 2
        for _ in range(n_moves):
            i, j = rng.choice(n, size=2, replace=False)
            if B[i, j]:
                B[i, j] = 0
                if rng.random() < 0.65 and (B[i] @ B[:, j]) == 0: B[j, i] = 1
            elif B[j, i]:
                B[j, i] = 0
                if rng.random() < 0.65 and (B[j] @ B[:, i]) == 0: B[i, j] = 1
            else:
                if (B[j] @ B[:, i]) == 0: B[i, j] = 1
        if rng.random() < 0.75:
            B = greedy_saturate_tf(B, rng)
        sc, info = eval_eq(B)
        if info is None: continue
        temp = 0.02 * (0.015 ** (step / steps))
        if sc >= cur_sc or rng.random() < math.exp(max(-30.0, (sc - cur_sc) / temp)):
            A, cur_sc, cur_info = B, sc, info
            lam, min_xp, imbal, irreg, x, p = info
            if min_xp > 1e-6 and irreg >= 0.015 and lam >= 0.90:
                v_lp, _, _ = ct_game_value(A, 1.0)
                if v_lp is not None and abs(v_lp - lam) < 1e-5:
                    sat_f = is_saturated_tf(A)
                    if lam >= 0.9999 and imbal > 1e-4:
                        best_tight_unbal = (lam, imbal, irreg, sat_f, A.copy(), x.copy(), p.copy())
                    if sat_f and (best_sat_prime is None or lam > best_sat_prime[0]):
                        if is_prime(A):
                            best_sat_prime = (lam, imbal, irreg, A.copy(), x.copy(), p.copy())

    out = {"n": n, "best_sat_prime": None, "best_tight_unbal": None}
    if best_sat_prime is not None:
        lam, imbal, irreg, bA, bx, bp = best_sat_prime
        # Compute 3-vertex/weighted moments (Var(d^-), TT_dens) for direct Flag-Algebra comparison!
        d_out = bA @ bx; d_in = bA.T @ bx
        var_in = float(np.sum(bx * (d_in - float(bx @ d_in)) ** 2))
        tt_wt = float(bx @ (bA * (bA @ np.diag(bx) @ bA)) @ bx)
        rmb, rt, rv = eval_coffee_drop_full(bA) if n <= 18 else (-1e9, None, None)
        out["best_sat_prime"] = {
            "n": n, "lam": round(lam, 6), "imbal_L1": round(imbal, 5), "irreg_L1": round(irreg, 5),
            "sat": True, "prime": True, "tt": int((bA * (bA @ bA)).sum()),
            "var_din_x": round(var_in, 6), "tt_wt": round(tt_wt, 6),
            "coffee_drop_max_RmB": round(rmb, 6) if rt is not None else None,
            "rising_best_t": rt, "rising_best_v": round(rv, 5) if rv is not None else None,
            "A": bA.tolist(), "x": bx.tolist(), "p": bp.tolist(),
        }
    if best_tight_unbal is not None:
        lam, imbal, irreg, sat_f, bA, bx, bp = best_tight_unbal
        out["best_tight_unbal"] = {
            "n": n, "lam": round(lam, 6), "imbal_L1": round(imbal, 5), "irreg_L1": round(irreg, 5),
            "sat": sat_f, "prime": is_prime(bA), "A": bA.tolist(), "x": bx.tolist(), "p": bp.tolist(),
        }
    return out


def sa_worker_3b_gap_prod(args):
    """Deep SA specifically trying to BREAK saturated d_i^2 <= l_i g_i (both imbal>=0.03 and unrestricted)."""
    n, seed, steps, seed_mats = args
    rng = np.random.default_rng(seed)
    if seed_mats and rng.random() < 0.5:
        base = np.array(seed_mats[int(rng.integers(len(seed_mats)))], dtype=np.int64)
        A = extend_prime_seed(base, n, rng) if len(base) <= n else greedy_saturate_tf(np.zeros((n, n), np.int64), rng)
    else:
        # Layered broken-join resaturated
        k = 2 if n >= 16 else 1
        h = 3 * k + 1
        sizes = [max(1, n // h)] * h
        while sum(sizes) < n: sizes[int(rng.integers(h))] += 1
        while sum(sizes) > n: sizes[int(np.argmax(sizes))] -= 1
        A = np.zeros((n, n), dtype=np.int64)
        off = np.cumsum([0] + sizes)
        for a in range(h):
            s0, e0 = off[a], off[a + 1]
            for i in range(s0, e0):
                for j in range(i + 1, e0): A[i, j] = 1
            for st in range(1, k + 1):
                b = (a + st) % h
                A[s0:e0, off[b]:off[b + 1]] = 1
        rows, cols = np.nonzero(A)
        sel = rng.choice(len(rows), size=max(1, int(len(rows) * rng.uniform(0.05, 0.25))), replace=False)
        A[rows[sel], cols[sel]] = 0
        A = greedy_saturate_tf(A, rng)

    u = rng.normal(0.0, 1.5, size=n)

    def ev(M, uv):
        if not is_tf(M): return None
        x = np.exp(uv - np.max(uv)); x /= x.sum()
        G = 1 - np.eye(n, dtype=np.int64) - M - M.T
        d = M @ x; l = M.T @ x; g = G @ x
        if np.min(d) <= 1e-8: return None
        imbal = float(np.linalg.norm(l - d, 1))
        rel = float(np.max((l * g - d * d) / (d * d)))
        pen = 5.0 * max(0.0, 0.03 - imbal)
        return rel + pen, rel, imbal, x

    cur = ev(A, u)
    if cur is None: u = np.zeros(n); cur = ev(A, u)
    if cur is None: return None
    best = (cur[1], cur[2], A.copy(), cur[3].copy()) if cur[2] >= 0.03 else (1e9, 0.0, A.copy(), cur[3].copy())
    cur_obj = cur[0]

    for step in range(steps):
        B = A.copy(); u2 = u.copy()
        if rng.random() < 0.65:
            idx = int(rng.integers(n))
            u2[idx] += rng.normal(0.0, 0.9 * (0.15 ** (step / steps)))
            u2 = np.clip(u2 - np.mean(u2), -6.5, 6.5)
        else:
            i, j = rng.choice(n, size=2, replace=False)
            if B[i, j]:
                B[i, j] = 0
                if rng.random() < 0.65 and (B[i] @ B[:, j]) == 0: B[j, i] = 1
            elif B[j, i]:
                B[j, i] = 0
                if rng.random() < 0.65 and (B[j] @ B[:, i]) == 0: B[i, j] = 1
            else:
                if (B[j] @ B[:, i]) == 0: B[i, j] = 1
            if rng.random() < 0.55:
                B = greedy_saturate_tf(B, rng)
        r = ev(B, u2)
        if r is None: continue
        if r[2] >= 0.03 and r[1] < best[0]:
            best = (r[1], r[2], B.copy(), r[3].copy())
        temp = 0.05 * (0.015 ** (step / steps))
        if r[0] <= cur_obj or rng.random() < math.exp(max(-30.0, (cur_obj - r[0]) / temp)):
            A, u, cur_obj = B, u2, r[0]

    if best[0] > 1e8: return None
    bA = greedy_saturate_tf(best[2], rng) if not is_saturated_tf(best[2]) else best[2]
    return {"n": n, "min_rel": float(best[0]), "imbal": float(best[1]), "sat": is_saturated_tf(bA), "A": bA.tolist(), "x": best[3].tolist()}


def save_p3(state, elapsed):
    state["elapsed_sec"] = round(elapsed, 1)
    tmp = "/content/attack2_p3_checkpoint.json.tmp"
    with open(tmp, "w") as f: json.dump(state, f, indent=2)
    os.replace(tmp, "/content/attack2_p3_checkpoint.json")

    lines = [
        "# Attack 2 Phase 3 Live Status — Deep Prime-Saturated Atlas, Coffee Drop & Gap-Product GPU Strike",
        f"- Elapsed: `{state['elapsed_sec']}s` (`{state['elapsed_sec']/60:.1f}m`) | Completed waves: `{state['waves_completed']}/25`",
        f"- **Global min IRREGULAR (`imbal >= 0.03`) saturated gap-product:** `{state['global_best_gp']['min_rel']:+.6f}` (n={state['global_best_gp']['n']}, imbal={state['global_best_gp']['imbal']}, source=`{state['global_best_gp']['source']}`)",
        f"- **Unbalanced tight TF hits (`lam >= 0.9999, imbal > 1e-4`):** `{len(state['unbalanced_tight_hits'])}`",
        f"- **Worst prime saturated rising Directed Coffee Drop (`max R - B`):** `{state['worst_coffee_drop_RmB']}`",
        "",
        "## Top PRIME SATURATED Irregular Extremizers (`sat = True`, `prime = True`, `supp = n`)",
        "| n | v(I+3A) | imbal | irreg | TT | Var(d^-) | rising v(C_t) | Coffee Drop R-B |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in state["top_sat_prime"][:18]:
        rv = f"{r['rising_best_v']:.5f}@{r['rising_best_t']}" if r.get("rising_best_v") is not None else "—"
        cd = f"{r['coffee_drop_max_RmB']:+.6f}" if r.get("coffee_drop_max_RmB") is not None else "—"
        vd = f"{r['var_din_x']:.5f}" if r.get("var_din_x") is not None else "—"
        lines.append(f"| {r['n']} | `{r['lam']:.6f}` | `{r['imbal_L1']:.4f}` | `{r['irreg_L1']:.4f}` | {r['tt']} | `{vd}` | `{rv}` | `{cd}` |")
    with open("/content/attack2_p3_status.md", "w") as f:
        f.write("\n".join(lines) + "\n")


def main():
    t0 = time.time()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"ATTACK 2 PHASE 3 STARTING on {device}, cpus={os.cpu_count()}...", flush=True)

    with open("/content/attack2_p2_checkpoint.json") as f:
        p2 = json.load(f)

    # Seed from Phase 2's best prime saturated irregular graphs!
    init_prime = p2["top_sat_prime"]
    state = {
        "waves_completed": 0,
        "global_best_gp": p2["global_best_irreg_gp"],
        "unbalanced_tight_hits": list(p2["unbalanced_tight_hits"]),
        "top_sat_prime": list(init_prime),
        "worst_coffee_drop_RmB": None,
        "wave_history": [],
    }
    # Enrich initial prime seeds with Coffee Drop & moments
    for r in state["top_sat_prime"]:
        A = np.array(r["A"], dtype=np.int64)
        bx = np.array(r["x"], dtype=np.float64)
        d_in = A.T @ bx
        r["var_din_x"] = round(float(np.sum(bx * (d_in - float(bx @ d_in)) ** 2)), 6)
        rmb, rt, rv = eval_coffee_drop_full(A) if len(A) <= 18 else (-1e9, None, None)
        r["coffee_drop_max_RmB"] = round(rmb, 6) if rt is not None else None
        r["rising_best_t"] = rt
        r["rising_best_v"] = round(rv, 5) if rv is not None else None
        if rt is not None and (state["worst_coffee_drop_RmB"] is None or rmb > state["worst_coffee_drop_RmB"]):
            state["worst_coffee_drop_RmB"] = round(rmb, 6)

    save_p3(state, time.time() - t0)
    n_workers = min(12, os.cpu_count() or 4)
    seen_sp = {(r["n"], r["lam"], r["imbal_L1"]) for r in state["top_sat_prime"]}

    for wave in range(1, 26):
        tw = time.time()
        print("=" * 78, flush=True)
        print(f"PHASE-3 WAVE {wave}/25 (elapsed {(tw-t0)/60:.1f}m)", flush=True)
        print("=" * 78, flush=True)

        seed_mats = [r["A"] for r in state["top_sat_prime"][:10]]
        # 3A: Deep Prime Saturated Irregular & Unbalanced Tight (n = 10..24)
        ns_3a = [10, 11, 12, 12, 13, 14, 15, 16, 17, 18, 20, 22]
        jobs_3a = [(n, 700000 * wave + n * 71 + i, 1600 if n <= 16 else 950, seed_mats) for i, n in enumerate(ns_3a)]
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_3a_prime_sat, j) for j in jobs_3a]):
                r = fut.result()
                if r["best_tight_unbal"] is not None:
                    state["unbalanced_tight_hits"].append(r["best_tight_unbal"])
                    print(f"  >>> UNBALANCED TIGHT TF HIT!! n={r['best_tight_unbal']['n']} lam={r['best_tight_unbal']['lam']} imbal={r['best_tight_unbal']['imbal_L1']}", flush=True)
                bp = r["best_sat_prime"]
                if bp is not None:
                    if bp["coffee_drop_max_RmB"] is not None:
                        if state["worst_coffee_drop_RmB"] is None or bp["coffee_drop_max_RmB"] > state["worst_coffee_drop_RmB"]:
                            state["worst_coffee_drop_RmB"] = bp["coffee_drop_max_RmB"]
                        if bp["coffee_drop_max_RmB"] > 1e-6:
                            print(f"  >>> DIRECTED COFFEE DROP PRIME SATURATED VIOLATION!! n={bp['n']} lam={bp['lam']} R-B={bp['coffee_drop_max_RmB']:+.6f}", flush=True)
                    k = (bp["n"], bp["lam"], bp["imbal_L1"])
                    if k not in seen_sp:
                        seen_sp.add(k)
                        state["top_sat_prime"].append(bp)
        state["top_sat_prime"].sort(key=lambda z: -z["lam"])
        state["top_sat_prime"] = state["top_sat_prime"][:35]

        # Polish top-4 newest/highest prime saturated extremizers on L4 GPU for saturated gap-product!
        top_mats = [np.array(r["A"], np.int64) for r in state["top_sat_prime"][:4]]
        gp_top = gpu_min_gap_product_256(top_mats, device, batch_starts=256, steps=500, min_imbal=0.03)
        for r, (grel, gimb, gx) in zip(state["top_sat_prime"][:4], gp_top):
            if grel < state["global_best_gp"]["min_rel"]:
                state["global_best_gp"] = {
                    "min_rel": round(grel, 6), "n": r["n"], "imbal": round(gimb, 4),
                    "source": f"p3_w{wave}:top_prime_n{r['n']}", "A": r["A"], "x": gx.tolist(),
                }

        # 3B: Deep Saturated Gap-Product Killer across n = 10..60
        ns_3b = [10, 12, 14, 16, 18, 20, 24, 28, 32, 40, 48, 60]
        jobs_3b = [(n, 800000 * wave + n * 89 + i, 1400 if n <= 20 else 750, seed_mats) for i, n in enumerate(ns_3b)]
        sa_3b = []
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_3b_gap_prod, j) for j in jobs_3b]):
                r = fut.result()
                if r is not None: sa_3b.append(r)
        sa_3b.sort(key=lambda r: r["min_rel"])
        gpu_pol = gpu_min_gap_product_256([np.array(r["A"], np.int64) for r in sa_3b[:6]], device, batch_starts=256, steps=500, min_imbal=0.03)
        w3b_min = 1e9
        for r, (grel, gimb, gx) in zip(sa_3b[:6], gpu_pol):
            bh = min(r["min_rel"], grel)
            w3b_min = min(w3b_min, bh)
            if bh < state["global_best_gp"]["min_rel"]:
                state["global_best_gp"] = {
                    "min_rel": round(bh, 6), "n": r["n"], "imbal": round(gimb if grel < r["min_rel"] else r["imbal"], 4),
                    "source": f"p3_w{wave}:3B_n{r['n']}", "A": r["A"], "x": (gx.tolist() if grel < r["min_rel"] else r["x"]),
                }

        state["waves_completed"] = wave
        state["wave_history"].append({
            "wave": wave, "sec": round(time.time() - tw, 1),
            "best_sat_lam": state["top_sat_prime"][0]["lam"],
            "w3b_min_gp": round(w3b_min, 6),
            "global_min_gp": state["global_best_gp"]["min_rel"],
            "worst_cd_RmB": state["worst_coffee_drop_RmB"],
            "tight_unbal": len(state["unbalanced_tight_hits"]),
        })
        save_p3(state, time.time() - t0)
        print(f"  [W{wave}/25] best_sat_lam={state['top_sat_prime'][0]['lam']:.6f} | global_gp={state['global_best_gp']['min_rel']:+.6f} | worst_CD_RmB={state['worst_coffee_drop_RmB']} | tight_unbal={len(state['unbalanced_tight_hits'])} ({time.time()-tw:.1f}s)\n", flush=True)

    print(f"ATTACK 2 PHASE 3 COMPLETE in {(time.time()-t0)/60:.1f}m!", flush=True)


if __name__ == "__main__":
    main()
