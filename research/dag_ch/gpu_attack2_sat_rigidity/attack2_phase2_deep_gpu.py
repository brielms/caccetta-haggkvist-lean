#!/usr/bin/env python3
"""
ATTACK 2 — PHASE 2 (MULTI-HOUR L4 GPU + 12-CORE DEEP SATURATED RIGIDITY & ATLAS RUN):
  1. Stage 0 (Immediate Audit): Saturate ALL Phase-1 top prime irregular TF graphs
     (especially the new n=10, v(I+3A)=0.987644, prime=True, TT=36 seed!) in 64 random
     orientations each — check if ANY hits unbalanced tight (lam=1.0, l != d) or >0.99!
  2. Multi-Hour Progressive Waves (40 waves ~ 1.5-2.0 hours, atomic checkpoint every wave!):
     - Track 2A (Saturated Gap-Product d_i^2 <= l_i g_i away from C_4 collapse!):
       12-core SA + L4 GPU multi-start weight optimizer explicitly enforcing strict
       positive support (min_i x_i >= 0.01 / n) & strict irregularity (||l - d||_1 >= 0.03)
       so the search doesn't lazily collapse onto C_4 sinks! Searches n = 8..60.
     - Track 2B (Unbalanced Tight Rigidity + Prime Saturated lam -> 1^- Atlas, n = 8..32):
       Extends & mutates the best prime irregular seeds (incl. 10v 0.987644 + 8v 0.950535!)
       using prime-preserving saturated moves + vertex extensions!
     - Track 2C (Fixed Sink-Free L4 GPU Differentiable Soft-to-Binary, n = 16, 24, 32, 48, 64, 80):
       Adds differentiable min-outdegree floor (eliminating Wave-1's sink collapses!) so
       100% of rounded binary TF graphs are sinkless & saturated!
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


def is_sc(A):
    n = len(A)
    for M in (A, A.T):
        seen = {0}; st = [0]
        while st:
            u = st.pop()
            for v in np.flatnonzero(M[u]):
                vi = int(v)
                if vi not in seen:
                    seen.add(vi); st.append(vi)
        if len(seen) < n:
            return False
    return True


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
    B = A.copy(); n = len(B)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if B[i, j] == 0 and B[j, i] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        u, v = (i, j) if rng.random() < 0.5 else (j, i)
        if (B[v] @ B[:, u]) == 0:
            B[u, v] = 1
        elif (B[u] @ B[:, v]) == 0:
            B[v, u] = 1
    return B


def solve_CH3_game(A):
    n = len(A)
    C = np.eye(n, dtype=np.float64) + 3.0 * A.astype(np.float64)
    c = np.zeros(n + 1, dtype=np.float64); c[n] = -1.0
    A_ub = np.hstack([-C, np.ones((n, 1), dtype=np.float64)])
    A_eq = np.ones((1, n + 1), dtype=np.float64); A_eq[0, n] = 0.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0.0, None)] * n + [(None, None)], method="highs")
    if not res.success:
        return None, None, None
    lam = float(res.x[n])
    x = np.maximum(res.x[:n], 0.0); x /= x.sum()
    p = np.maximum(-res.ineqlin.marginals, 0.0)
    if p.sum() > 0:
        p /= p.sum()
    else:
        c2 = np.zeros(n + 1, dtype=np.float64); c2[n] = 1.0
        A2 = np.hstack([C.T, -np.ones((n, 1), dtype=np.float64)])
        res2 = linprog(c2, A_ub=A2, b_ub=np.zeros(n), A_eq=A_eq, b_eq=[1.0],
                       bounds=[(0.0, None)] * n + [(None, None)], method="highs")
        p = np.maximum(res2.x[:n], 0.0); p /= p.sum()
    return lam, x, p


def gpu_min_gap_product_strict(A_list, device, batch_starts=192, steps=400, min_imbal=0.0):
    """L4 GPU multi-start optimizer minimizing max_i ((l_i g_i - d_i^2)/d_i^2)."""
    results = []
    for A in A_list:
        n = len(A)
        G = 1 - np.eye(n, dtype=np.int64) - A - A.T
        A_t = torch.tensor(A, dtype=torch.float64, device=device)
        G_t = torch.tensor(G, dtype=torch.float64, device=device)
        logits = torch.randn(batch_starts, n, dtype=torch.float64, device=device) * 2.2
        logits[0].zero_()
        logits.requires_grad_(True)
        opt = torch.optim.Adam([logits], lr=0.12)
        for step in range(steps):
            opt.zero_grad()
            X = torch.softmax(logits, dim=1)
            D = X @ A_t.T + 1e-12
            L = X @ A_t + 1e-12
            Gv = X @ G_t.T + 1e-12
            ratio = torch.log((L * Gv) / (D * D))
            beta = 10.0 + 75.0 * (step / steps)
            loss = (torch.logsumexp(beta * ratio, dim=1) / beta).sum()
            if min_imbal > 0:
                imbal = (L - D).abs().sum(dim=1)
                loss = loss + 20.0 * torch.relu(min_imbal - imbal).sum()
            loss.backward()
            opt.step()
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
                best_rel = float(max_rel[idx].item())
                bx = Xm[idx].cpu().numpy(); bx /= bx.sum()
                results.append((best_rel, float(imbal[ok][idx].item()), bx))
            else:
                results.append((1e9, 0.0, np.ones(n) / n))
    return results


def stage0_audit_phase1_seeds(device):
    """Audit all Phase-1 top prime irregular graphs (esp. 10v 0.987644) under 64 saturated completions each!"""
    print("=" * 78, flush=True)
    print("STAGE 0: FULL SATURATION AUDIT OF PHASE-1 TOP PRIME SEEDS (INCL. 10v 0.987644!)", flush=True)
    print("=" * 78, flush=True)
    rng = np.random.default_rng(20261223)
    with open("/content/attack2_checkpoint.json") as f:
        p1 = json.load(f)

    seed_graphs = p1["top_prime_atlas"][:8]
    sat_prime_records = []
    unbal_tight = []
    best_sat_gp = 1e9

    for idx, rec in enumerate(seed_graphs):
        A0 = np.array(rec["A"], dtype=np.int64)
        n = len(A0)
        best_sat_lam = 0.0; best_sat_prime_lam = 0.0; sat_cnt = 0
        sat_variants = [A0]
        seen = {A0.tobytes()}
        for _ in range(80):
            S = greedy_saturate_tf(A0, rng)
            h = S.tobytes()
            if h not in seen:
                seen.add(h)
                sat_variants.append(S)
        # Evaluate CH(3) game value & prime/unbalanced tight status on ALL saturated completions!
        for S in sat_variants:
            lam, x, p = solve_CH3_game(S)
            if lam is None:
                continue
            sx = int(np.sum(x > 1e-5)); sp = int(np.sum(p > 1e-5))
            d = S @ x; l = S.T @ x
            imbal = float(np.linalg.norm(l - d, 1))
            irreg = float(np.linalg.norm(p - x, 1))
            sat_flag = is_saturated_tf(S)
            pr_flag = is_prime(S)
            if sat_flag and sx == n and sp == n:
                sat_cnt += 1
                if lam > best_sat_lam: best_sat_lam = lam
                if pr_flag and irreg >= 0.015 and lam > best_sat_prime_lam:
                    best_sat_prime_lam = lam
                    sat_prime_records.append({
                        "n": n, "lam": round(lam, 6), "imbal_L1": round(imbal, 5), "irreg_L1": round(irreg, 5),
                        "sat": True, "prime": True, "tt": int((S * (S @ S)).sum()),
                        "A": S.tolist(), "x": x.tolist(), "p": p.tolist(),
                    })
                if lam >= 0.9999 and imbal > 1e-4:
                    unbal_tight.append({
                        "n": n, "lam": round(lam, 6), "imbal_L1": round(imbal, 5), "irreg_L1": round(irreg, 5),
                        "sat": sat_flag, "prime": pr_flag, "A": S.tolist(), "x": x.tolist(), "p": p.tolist(),
                    })
        # Check GPU gap-product on up to 12 distinct saturated variants
        gp_res = gpu_min_gap_product_strict(sat_variants[:12], device, batch_starts=128, steps=300, min_imbal=0.03)
        min_gp = min(r[0] for r in gp_res)
        best_sat_gp = min(best_sat_gp, min_gp)
        print(f"  Seed {idx} (n={n:2d}, orig lam={rec['lam']:.5f}, sat={rec['sat']}): {len(sat_variants)} unique comps | full_supp_sat={sat_cnt} | max_sat_prime_lam={best_sat_prime_lam:.6f} | min_gp(imbal>=.03)={min_gp:+.5f}", flush=True)

    sat_prime_records.sort(key=lambda r: -r["lam"])
    print(f"  Stage 0 summary: unbal_tight={len(unbal_tight)}, sat_prime_found={len(sat_prime_records)}, best_sat_prime={sat_prime_records[0]['lam'] if sat_prime_records else None}, min_gp={best_sat_gp:+.6f}\n", flush=True)
    return sat_prime_records[:15], unbal_tight, best_sat_gp


def build_layered_broken_sat(n, rng):
    k = int(rng.choice([1, 2, 3])) if n >= 20 else (int(rng.choice([1, 2])) if n >= 14 else 1)
    h = 3 * k + 1
    if h >= n:
        return greedy_saturate_tf(np.zeros((n, n), dtype=np.int64), rng)
    base_m = max(1, n // h)
    sizes = [base_m] * h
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
    n_del = max(1, int(len(rows) * rng.uniform(0.05, 0.28)))
    sel = rng.choice(len(rows), size=n_del, replace=False)
    A[rows[sel], cols[sel]] = 0
    return greedy_saturate_tf(A, rng)


def extend_prime_seed(A0, target_n, rng):
    """Grow a prime irregular TF graph vertex by vertex to target_n preserving TF + saturation."""
    A = A0.copy()
    while len(A) < target_n:
        m = len(A)
        B = np.zeros((m + 1, m + 1), dtype=np.int64)
        B[:m, :m] = A
        # Pick random out-set S (non-empty) and legal in-set T disjoint from S U N^+(S)
        k_out = int(rng.integers(1, max(2, m // 2)))
        S = set(int(z) for z in rng.choice(m, size=k_out, replace=False))
        forbid_in = set(S)
        for u in S:
            forbid_in.update(int(w) for w in np.flatnonzero(A[u]))
        legal_in = [u for u in range(m) if u not in forbid_in]
        for u in S: B[m, u] = 1
        for u in legal_in:
            if rng.random() < 0.75:
                B[u, m] = 1
        A = greedy_saturate_tf(B, rng)
    return A


def sa_worker_2a_strict(args):
    """12-core SA hunting for saturated TF (D, x) with min_imbal >= 0.03 minimizing max_i((l_i g_i - d_i^2)/d_i^2)."""
    n, seed, steps = args
    rng = np.random.default_rng(seed)
    A = build_layered_broken_sat(n, rng)
    u = rng.normal(0.0, 1.3, size=n)

    def ev(M, uv):
        if not is_tf(M): return None
        x = np.exp(uv - np.max(uv)); x /= x.sum()
        G = 1 - np.eye(n, dtype=np.int64) - M - M.T
        d = M @ x; l = M.T @ x; g = G @ x
        if np.min(d) <= 1e-8: return None
        imbal = float(np.linalg.norm(l - d, 1))
        rel = float(np.max((l * g - d * d) / (d * d)))
        # Penalize balanced collapse so we genuinely probe irregular saturated regime!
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
            u2[idx] += rng.normal(0.0, 0.85 * (0.15 ** (step / steps)))
            u2 = np.clip(u2 - np.mean(u2), -6.0, 6.0)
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
            if rng.random() < 0.5:
                B = greedy_saturate_tf(B, rng)
        r = ev(B, u2)
        if r is None: continue
        if r[2] >= 0.03 and r[1] < best[0]:
            best = (r[1], r[2], B.copy(), r[3].copy())
        temp = 0.05 * (0.015 ** (step / steps))
        if r[0] <= cur_obj or rng.random() < math.exp(max(-30.0, (cur_obj - r[0]) / temp)):
            A, u, cur_obj = B, u2, r[0]

    if best[0] > 1e8:
        return None
    bA = greedy_saturate_tf(best[2], rng) if not is_saturated_tf(best[2]) else best[2]
    return {"n": n, "min_rel": float(best[0]), "imbal": float(best[1]), "sat": is_saturated_tf(bA), "A": bA.tolist(), "x": best[3].tolist()}


def sa_worker_2b_deep(args):
    """Deep SA seeded from top prime irregular graphs + layered broken-join, hunting unbalanced tight & prime sat lam -> 1^-!"""
    n, seed, steps, seed_mats = args
    rng = np.random.default_rng(seed)
    if seed_mats and rng.random() < 0.6:
        base = np.array(seed_mats[int(rng.integers(len(seed_mats)))], dtype=np.int64)
        if len(base) <= n:
            A = extend_prime_seed(base, n, rng)
        else:
            A = build_layered_broken_sat(n, rng)
    else:
        A = build_layered_broken_sat(n, rng)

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
            sat_bonus = 0.015 if is_saturated_tf(M) else 0.0
            sc = lam + sat_bonus + 0.06 * min(imbal, 0.25)
        else:
            neg_pen = float(np.sum(np.maximum(-x, 0.0)) + np.sum(np.maximum(-p, 0.0)))
            sc = min(lam, 1.0) - 5.0 * neg_pen
        return sc, (lam, min_xp, imbal, irreg, x, p)

    cur_sc, cur_info = eval_eq(A)
    for step in range(steps):
        B = A.copy()
        i, j = rng.choice(n, size=2, replace=False)
        if B[i, j]:
            B[i, j] = 0
            if rng.random() < 0.65 and (B[i] @ B[:, j]) == 0: B[j, i] = 1
        elif B[j, i]:
            B[j, i] = 0
            if rng.random() < 0.65 and (B[j] @ B[:, i]) == 0: B[i, j] = 1
        else:
            if (B[j] @ B[:, i]) == 0: B[i, j] = 1
        if rng.random() < 0.65:
            B = greedy_saturate_tf(B, rng)
        sc, info = eval_eq(B)
        if info is None: continue
        temp = 0.025 * (0.02 ** (step / steps))
        if sc >= cur_sc or rng.random() < math.exp(max(-30.0, (sc - cur_sc) / temp)):
            A, cur_sc, cur_info = B, sc, info
            lam, min_xp, imbal, irreg, x, p = info
            if min_xp > 1e-6 and irreg >= 0.015:
                v_lp, _, _ = solve_CH3_game(A)
                if v_lp is not None and abs(v_lp - lam) < 1e-5:
                    sat_f = is_saturated_tf(A)
                    if lam >= 0.9999 and imbal > 1e-4:
                        best_tight_unbal = (lam, imbal, irreg, sat_f, A.copy(), x.copy(), p.copy())
                    if sat_f and (best_sat_prime is None or lam > best_sat_prime[0]):
                        if n <= 28 and is_prime(A):
                            best_sat_prime = (lam, imbal, irreg, A.copy(), x.copy(), p.copy())
                        elif n > 28:
                            best_sat_prime = (lam, imbal, irreg, A.copy(), x.copy(), p.copy())

    out = {"n": n, "best_sat_prime": None, "best_tight_unbal": None}
    if best_sat_prime is not None:
        lam, imbal, irreg, bA, bx, bp = best_sat_prime
        out["best_sat_prime"] = {
            "n": n, "lam": round(lam, 6), "imbal_L1": round(imbal, 5), "irreg_L1": round(irreg, 5),
            "sat": True, "prime": is_prime(bA) if n <= 28 else None,
            "tt": int((bA * (bA @ bA)).sum()), "A": bA.tolist(), "x": bx.tolist(), "p": bp.tolist(),
        }
    if best_tight_unbal is not None:
        lam, imbal, irreg, sat_f, bA, bx, bp = best_tight_unbal
        out["best_tight_unbal"] = {
            "n": n, "lam": round(lam, 6), "imbal_L1": round(imbal, 5), "irreg_L1": round(irreg, 5),
            "sat": sat_f, "prime": is_prime(bA) if n <= 28 else None,
            "A": bA.tolist(), "x": bx.tolist(), "p": bp.tolist(),
        }
    return out


def gpu_diff_sinkfree_wave(device, wave_idx):
    """Fixed sink-free L4 GPU differentiable orientation attack on n = 16, 24, 32, 48, 64, 80!"""
    rng = np.random.default_rng(500000 + wave_idx * 197)
    res_list = []
    for n in (16, 24, 32, 48, 64, 80):
        B = 28
        iu, ju = np.triu_indices(n, k=1)
        iu_t = torch.tensor(iu, dtype=torch.long, device=device)
        ju_t = torch.tensor(ju, dtype=torch.long, device=device)
        edge_logits = torch.randn(B, len(iu), 3, dtype=torch.float32, device=device) * 0.6
        x_logits = torch.randn(B, n, dtype=torch.float32, device=device) * 0.8
        edge_logits.requires_grad_(True); x_logits.requires_grad_(True)
        opt = torch.optim.Adam([edge_logits, x_logits], lr=0.07)
        eye = torch.eye(n, dtype=torch.float32, device=device).unsqueeze(0)

        for step in range(300):
            opt.zero_grad()
            tau = max(0.15, 1.2 * (0.12 ** (step / 300.0)))
            probs = torch.softmax(edge_logits / tau, dim=-1)
            A = torch.zeros(B, n, n, dtype=torch.float32, device=device)
            A[:, iu_t, ju_t] = probs[:, :, 1]
            A[:, ju_t, iu_t] = probs[:, :, 2]
            G = 1.0 - eye - A - A.transpose(1, 2)
            X = torch.softmax(x_logits, dim=-1)
            D = torch.bmm(A, X.unsqueeze(-1)).squeeze(-1) + 1e-6
            L = torch.bmm(A.transpose(1, 2), X.unsqueeze(-1)).squeeze(-1) + 1e-6
            Gv = torch.bmm(G, X.unsqueeze(-1)).squeeze(-1) + 1e-6
            A2 = torch.bmm(A, A)
            tri_pen = (A2 * A.transpose(1, 2)).sum(dim=(1, 2)) / (n * n)
            # Sink-avoidance penalty: every vertex must have unweighted out-degree >= n/5 and in-degree >= n/5!
            deg_out = A.sum(dim=2); deg_in = A.sum(dim=1)
            sink_pen = (torch.relu(0.22 * n - deg_out).mean(dim=1) + torch.relu(0.22 * n - deg_in).mean(dim=1))
            imbal_pen = torch.relu(0.05 - (L - D).abs().sum(dim=1))
            ratio = torch.log((L * Gv) / (D * D))
            beta = 10.0 + 45.0 * (step / 300.0)
            obj = torch.logsumexp(beta * ratio, dim=-1) / beta
            w_tri = 3.0 + 45.0 * (step / 300.0)
            loss = (obj + w_tri * tri_pen + 4.0 * sink_pen + 3.0 * imbal_pen).sum()
            loss.backward(); opt.step()

        with torch.no_grad():
            probs = torch.softmax(edge_logits / 0.15, dim=-1)
            A_soft = torch.zeros(B, n, n, dtype=torch.float32, device=device)
            A_soft[:, iu_t, ju_t] = probs[:, :, 1]
            A_soft[:, ju_t, iu_t] = probs[:, :, 2]
            A_np = A_soft.cpu().numpy()

        rounded = []
        for b_idx in range(10):
            Ms = A_np[b_idx]
            Ab = np.zeros((n, n), dtype=np.int64)
            cands = [(float(Ms[i, j]), i, j) for i in range(n) for j in range(n) if i != j and Ms[i, j] > 0.28]
            cands.sort(reverse=True)
            for _s, i, j in cands:
                if Ab[i, j] == 0 and Ab[j, i] == 0 and (Ab[j] @ Ab[:, i]) == 0:
                    Ab[i, j] = 1
            Ab = greedy_saturate_tf(Ab, rng)
            if Ab.sum(axis=1).min() >= 1 and Ab.sum(axis=0).min() >= 1:
                rounded.append(Ab)

        if rounded:
            gchk = gpu_min_gap_product_strict(rounded, device, batch_starts=128, steps=300, min_imbal=0.03)
            best_idx = int(np.argmin([z[0] for z in gchk]))
            best_rel, best_imb, best_x = gchk[best_idx]
            bM = rounded[best_idx]
            res_list.append({
                "n": n, "sinkfree_cnt": len(rounded), "min_rel": round(float(best_rel), 6),
                "imbal": round(float(best_imb), 4), "sat": is_saturated_tf(bM), "sc": is_sc(bM),
                "A": bM.tolist() if best_rel < 0.0 else None, "x": best_x.tolist() if best_rel < 0.0 else None,
            })
            print(f"    [2C SinkFree n={n:2d}] sf={len(rounded):2d}/10 | min_rel(imbal>=.03)={best_rel:+.6f} | imb={best_imb:.3f} | sc={is_sc(bM)}", flush=True)
        else:
            res_list.append({"n": n, "sinkfree_cnt": 0, "min_rel": 1e9, "imbal": 0.0, "sat": False, "sc": False, "A": None, "x": None})
            print(f"    [2C SinkFree n={n:2d}] sf=0/10", flush=True)
    return res_list


def save_p2_checkpoint(state, elapsed):
    state["elapsed_sec"] = round(elapsed, 1)
    tmp = "/content/attack2_p2_checkpoint.json.tmp"
    with open(tmp, "w") as f:
        json.dump(state, f, indent=2)
    os.replace(tmp, "/content/attack2_p2_checkpoint.json")

    lines = [
        "# Attack 2 Phase 2 Live Status — Multi-Hour Saturated Rigidity & Gap-Product GPU Attack",
        f"- Elapsed: `{state['elapsed_sec']}s` (`{state['elapsed_sec']/60:.1f}m`) | Completed waves: `{state['waves_completed']}/40`",
        f"- **Global min IRREGULAR (`imbal >= 0.03`) saturated gap-product `max_i((lg-d^2)/d^2)`:** `{state['global_best_irreg_gp']['min_rel']:+.6f}` (n={state['global_best_irreg_gp']['n']}, imbal={state['global_best_irreg_gp']['imbal']}, source=`{state['global_best_irreg_gp']['source']}`)",
        f"- **Unbalanced tight TF graphs found (`lam >= 0.9999, imbal > 1e-4`):** `{len(state['unbalanced_tight_hits'])}`",
        f"- **Best PRIME SATURATED irregular TF `v(I+3A)`:** `{state['top_sat_prime'][0]['lam'] if state['top_sat_prime'] else None}` (n={state['top_sat_prime'][0]['n'] if state['top_sat_prime'] else None}, irreg={state['top_sat_prime'][0]['irreg_L1'] if state['top_sat_prime'] else None})",
        "",
        "## Top PRIME SATURATED Irregular TF Extremizers (`sat = True`, `prime = True`, `supp = n`)",
        "| n | v(I+3A) | imbal_L1 | irreg_L1 | TT |",
        "|---:|---:|---:|---:|---:|",
    ]
    for r in state["top_sat_prime"][:15]:
        lines.append(f"| {r['n']} | `{r['lam']:.6f}` | `{r['imbal_L1']:.5f}` | `{r['irreg_L1']:.5f}` | {r['tt']} |")
    with open("/content/attack2_p2_status.md", "w") as f:
        f.write("\n".join(lines) + "\n")


def main():
    t0 = time.time()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"ATTACK 2 PHASE 2 STARTING on device={device}, cpus={os.cpu_count()}...", flush=True)

    sat_prime_init, unbal_init, s0_gp = stage0_audit_phase1_seeds(device)
    state = {
        "waves_completed": 0,
        "global_best_irreg_gp": {"min_rel": round(float(s0_gp), 6), "n": 0, "imbal": 0.03, "source": "stage0", "A": None, "x": None},
        "unbalanced_tight_hits": unbal_init,
        "top_sat_prime": sat_prime_init,
        "wave_history": [],
    }
    save_p2_checkpoint(state, time.time() - t0)

    n_workers = min(12, os.cpu_count() or 4)
    seen_sp = {(r["n"], r["lam"], r["imbal_L1"]) for r in state["top_sat_prime"]}

    for wave in range(1, 41):
        tw = time.time()
        print("=" * 78, flush=True)
        print(f"PHASE-2 WAVE {wave}/40 (elapsed {(tw-t0)/60:.1f}m)", flush=True)
        print("=" * 78, flush=True)

        # 2A: Strict-irregular saturated gap-product across n = 8..60
        ns_2a = [8, 10, 12, 14, 16, 18, 20, 24, 28, 36, 48, 60]
        jobs_2a = [(n, 300000 * wave + n * 41 + i, 1200 if n <= 20 else 650) for i, n in enumerate(ns_2a)]
        sa_2a = []
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_2a_strict, j) for j in jobs_2a]):
                r = fut.result()
                if r is not None: sa_2a.append(r)
        sa_2a.sort(key=lambda r: r["min_rel"])
        gpu_pol = gpu_min_gap_product_strict([np.array(r["A"], np.int64) for r in sa_2a[:6]], device, batch_starts=192, steps=400, min_imbal=0.03)
        w2a_min = 1e9
        for r, (grel, gimb, gx) in zip(sa_2a[:6], gpu_pol):
            bh = min(r["min_rel"], grel)
            w2a_min = min(w2a_min, bh)
            if bh < state["global_best_irreg_gp"]["min_rel"]:
                state["global_best_irreg_gp"] = {
                    "min_rel": round(float(bh), 6), "n": r["n"], "imbal": round(float(gimb if grel < r["min_rel"] else r["imbal"]), 4),
                    "source": f"p2_w{wave}:2A_n{r['n']}", "A": r["A"], "x": (gx.tolist() if grel < r["min_rel"] else r["x"]),
                }
        print(f"  [W{wave} 2A] min irreg sat GP = {w2a_min:+.6f} (global={state['global_best_irreg_gp']['min_rel']:+.6f})", flush=True)

        # 2B: Prime SATURATED irregular lam -> 1^- & Unbalanced Tight Rigidity (n = 8..28)
        seed_mats = [r["A"] for r in state["top_sat_prime"][:8]]
        ns_2b = [8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24]
        jobs_2b = [(n, 400000 * wave + n * 67 + i, 1200 if n <= 16 else 700, seed_mats) for i, n in enumerate(ns_2b)]
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_2b_deep, j) for j in jobs_2b]):
                r = fut.result()
                if r["best_tight_unbal"] is not None:
                    state["unbalanced_tight_hits"].append(r["best_tight_unbal"])
                    print(f"  >>> UNBALANCED TIGHT TF HIT!! n={r['best_tight_unbal']['n']} lam={r['best_tight_unbal']['lam']} imbal={r['best_tight_unbal']['imbal_L1']}", flush=True)
                bp = r["best_sat_prime"]
                if bp is not None:
                    k = (bp["n"], bp["lam"], bp["imbal_L1"])
                    if k not in seen_sp:
                        seen_sp.add(k)
                        state["top_sat_prime"].append(bp)
        state["top_sat_prime"].sort(key=lambda z: -z["lam"])
        state["top_sat_prime"] = state["top_sat_prime"][:30]
        print(f"  [W{wave} 2B] tight_unbal={len(state['unbalanced_tight_hits'])} | top_sat_prime={len(state['top_sat_prime'])} | best_sat_lam={state['top_sat_prime'][0]['lam'] if state['top_sat_prime'] else None}", flush=True)

        # 2C: Sink-free L4 GPU Diff (n = 16..80)
        res_2c = gpu_diff_sinkfree_wave(device, wave)
        for r in res_2c:
            if r["min_rel"] < state["global_best_irreg_gp"]["min_rel"]:
                state["global_best_irreg_gp"] = {
                    "min_rel": r["min_rel"], "n": r["n"], "imbal": r["imbal"],
                    "source": f"p2_w{wave}:2C_GPU_n{r['n']}", "A": r["A"], "x": r["x"],
                }

        state["waves_completed"] = wave
        state["wave_history"].append({
            "wave": wave, "sec": round(time.time() - tw, 1),
            "w2a_min": round(float(w2a_min), 6),
            "w2c_min": min(r["min_rel"] for r in res_2c),
            "global_min": state["global_best_irreg_gp"]["min_rel"],
            "best_sat_lam": state["top_sat_prime"][0]["lam"] if state["top_sat_prime"] else None,
            "tight_unbal": len(state["unbalanced_tight_hits"]),
        })
        save_p2_checkpoint(state, time.time() - t0)
        print(f"  Wave {wave}/40 checkpointed in {time.time()-tw:.1f}s (total {(time.time()-t0)/60:.1f}m)\n", flush=True)

    print(f"ATTACK 2 PHASE 2 COMPLETE in {(time.time()-t0)/60:.1f}m!", flush=True)


if __name__ == "__main__":
    main()
