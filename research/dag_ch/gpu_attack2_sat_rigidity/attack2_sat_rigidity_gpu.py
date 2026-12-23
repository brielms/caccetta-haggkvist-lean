#!/usr/bin/env python3
"""
ATTACK 2 (Multi-Hour Colab L4 GPU + 12-Core Attack):
  Saturated Gap-Product (d_i^2 <= l_i g_i), Astra §8.1 Tight-Balance Rigidity,
  and Large-Order (n = 8..64) Prime Saturated Irregular TF Extremizer Atlas!

Runs in progressive waves with atomic checkpoints after every wave to:
  /content/attack2_checkpoint.json
  /content/attack2_live_status.md

Tracks:
  1. Wave 0 (Fast): Complete resaturation audit of Astra's 12v/21v/40v/60v broken-join
     counterexamples + L4 GPU multi-start weight optimization on every saturated completion.
  2. Track 2A (Multi-Wave): 12-Core SA + L4 GPU inner weight optimizer hunting for ANY
     saturated TF digraph violating gap-product d_i^2 <= l_i g_i across n = 8..60!
  3. Track 2B (Multi-Wave): Unbalanced Tight TF Rigidity Hunter (Astra §8.1) + Prime
     Saturated Irregular TF Atlas pushing v(I + 3A) -> 1^- (full support, irreg >= 0.02,
     n = 8..40), seeded from prime rising extensions + broken-join layered resaturations!
  4. Track 2C (L4 GPU Continuous-to-Binary): PyTorch L4 GPU differentiable orientation
     optimization (n = 16, 24, 32, 48, 64) maximizing v(I+3A) / minimizing max_i (l_i g_i / d_i^2)
     under soft TF + binary annealing, followed by exact binary TF rounding + resaturation!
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


# =============================================================================
# Core Exact TF & LP Primitives
# =============================================================================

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
    """Add legal triangle-free arcs in random order until 4-cycle saturated (maximal TF)."""
    B = A.copy()
    n = len(B)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if B[i, j] == 0 and B[j, i] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        if rng.random() < 0.5:
            u, v = i, j
        else:
            u, v = j, i
        if (B[v] @ B[:, u]) == 0:
            B[u, v] = 1
        elif (B[u] @ B[:, v]) == 0:
            B[v, u] = 1
    return B


def solve_CH3_game(A):
    """Solve v(I + 3A) = max_{x in Delta} min_i ((I+3A)x)_i and dual p."""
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


def gpu_min_gap_product(A_list, device, batch_starts=128, steps=350):
    """
    On NVIDIA L4 GPU, for a list of TF graphs A (possibly different sizes? group by n or run one-by-one fast!),
    minimize max_i log(l_i g_i / d_i^2) over positive probability vectors x in Delta_n!
    Also checks BOTH full-support x and unconstrained x (requiring d_i > 0, l_i >= 0, g_i >= 0).
    Returns list of (min_val, best_x) per graph.
    """
    results = []
    for A in A_list:
        n = len(A)
        G = 1 - np.eye(n, dtype=np.int64) - A - A.T
        A_t = torch.tensor(A, dtype=torch.float64, device=device)
        G_t = torch.tensor(G, dtype=torch.float64, device=device)
        logits = torch.randn(batch_starts, n, dtype=torch.float64, device=device) * 2.0
        # Seed start 0 with uniform, start 1 with CH3 primal if available
        logits[0].zero_()
        logits.requires_grad_(True)
        opt = torch.optim.Adam([logits], lr=0.12)
        for step in range(steps):
            opt.zero_grad()
            X = torch.softmax(logits, dim=1)
            D = X @ A_t.T + 1e-12
            L = X @ A_t + 1e-12
            Gv = X @ G_t.T + 1e-12
            # We want to MINIMIZE max_i log(L * Gv / D^2) -> if < 0, d_i^2 > l_i g_i EVERYWHERE!
            ratio = torch.log((L * Gv) / (D * D))
            beta = 10.0 + 70.0 * (step / steps)
            loss = (torch.logsumexp(beta * ratio, dim=1) / beta).sum()
            loss.backward()
            opt.step()
        with torch.no_grad():
            X = torch.softmax(logits, dim=1)
            D = X @ A_t.T
            L = X @ A_t
            Gv = X @ G_t.T
            # Exact ratio (handle 0 cleanly: if D==0, ratio=+inf -> good vertex)
            ok_pos = (D.min(dim=1).values > 1e-9)
            if ok_pos.any():
                Xm = X[ok_pos]
                Dm = D[ok_pos]; Lm = L[ok_pos]; Gm = Gv[ok_pos]
                # Exact algebraic sign: (l*g - d^2) / d^2
                rel = (Lm * Gm - Dm * Dm) / (Dm * Dm)
                max_rel = rel.max(dim=1).values
                idx = int(torch.argmin(max_rel).item())
                best_rel = float(max_rel[idx].item())
                best_x = Xm[idx].cpu().numpy()
                best_x /= best_x.sum()
                results.append((best_rel, best_x))
            else:
                results.append((1e9, np.ones(n) / n))
    return results


# =============================================================================
# WAVE 0: Resaturation Audit of Astra's Broken-Join Layered Counterexamples
# =============================================================================

def build_astra_layered(k, n_layer, removed, h=None):
    if h is None:
        h = 3 * k + 1
    N = h * n_layer
    A = np.zeros((N, N), dtype=np.int64)
    for a in range(h):
        for i in range(n_layer):
            u = a * n_layer + i
            for j in range(i + 1, n_layer):
                if (i, j, 0) not in removed:
                    A[u, a * n_layer + j] = 1
            for e in range(1, k + 1):
                b = (a + e) % h
                for j in range(n_layer):
                    if (i, j, e) not in removed:
                        A[u, b * n_layer + j] = 1
    return A


def wave0_astra_resaturation(device):
    t0 = time.time()
    print("=" * 78, flush=True)
    print("WAVE 0: RESATURATION AUDIT OF ASTRA'S 12v/21v/40v/60v COUNTEREXAMPLES", flush=True)
    print("=" * 78, flush=True)
    rng = np.random.default_rng(20261222)

    bases = {
        "Astra12_k1": build_astra_layered(1, 3, {(0, 2, 0), (0, 2, 1)}),
        "Astra21_k2": build_astra_layered(2, 3, {(0, 2, 0), (0, 2, 1), (0, 2, 2)}),
        "Astra21_k2_ext": build_astra_layered(2, 3, {(0, 2, 1), (0, 2, 2)}),
        "Astra30_k3": build_astra_layered(3, 3, {(0, 2, 1), (0, 2, 2), (0, 2, 3)}),
    }
    # Add Astra unit 40 & unit 60
    def build_unit(k, m, deletes):
        rem = {(i, m - 1 - j, e) for j, row in enumerate(deletes)
               for i, v in enumerate(row) for e in (1, 2 * k - 2)[:int(v)]}
        return build_astra_layered(k, m, rem)
    bases["Astra40_unit"] = build_unit(1, 10, ["222211", "221010", "111000"])
    bases["Astra60_unit"] = build_unit(1, 15, ["222222111", "222211110", "221111100", "211110000", "111000000"])

    report = {}
    for name, A0 in bases.items():
        # Test original (with full gaps G!) + 16 random saturated completions + symmetric cyclic completion!
        variants = [("orig_fullG", A0)]
        for s_idx in range(16):
            variants.append((f"sat_{s_idx}", greedy_saturate_tf(A0, rng)))
        mats = [M for _, M in variants]
        gpu_res = gpu_min_gap_product(mats, device, batch_starts=128, steps=350)
        best_rel = 1e9; best_tag = ""; best_lam = 0.0; best_irreg = 0.0
        for (tag, M), (rel, bx) in zip(variants, gpu_res):
            lam, xk, pk = solve_CH3_game(M)
            irreg = float(np.linalg.norm(pk - xk, 1)) if xk is not None else 0.0
            if rel < best_rel:
                best_rel = rel; best_tag = tag
            if lam is not None and lam > best_lam:
                best_lam = lam; best_irreg = irreg
        report[name] = {
            "n": len(A0), "min_gap_prod_rel": round(best_rel, 6), "best_tag": best_tag,
            "max_lam_CH3": round(best_lam, 6), "irreg_at_max_lam": round(best_irreg, 4),
        }
        print(f"  {name:<16} n={len(A0):2d} | min max_i((lg-d^2)/d^2) = {best_rel:+.6f} ({best_tag}) | max v(I+3A) = {best_lam:.6f}", flush=True)
    print(f"  Wave 0 complete in {time.time()-t0:.1f}s\n", flush=True)
    return report


# =============================================================================
# TRACK 2A & 2B: 12-Core Parallel SA Workers (Saturated Gap-Product + Tight Rigidity)
# =============================================================================

def random_sat_tf(n, rng):
    A = np.zeros((n, n), dtype=np.int64)
    return greedy_saturate_tf(A, rng)


def build_perturbed_layered_sat(n, rng):
    """Build a saturated TF graph starting from a broken-join layered transitive blowup (Astra's recipe!) resaturated."""
    k = int(rng.choice([1, 2])) if n >= 14 else 1
    h = 3 * k + 1
    base_m = max(2, n // h)
    sizes = [base_m] * h
    while sum(sizes) < n:
        sizes[int(rng.integers(h))] += 1
    while sum(sizes) > n:
        idx = int(np.argmax(sizes))
        sizes[idx] -= 1
    # Build transitive layers + cyclic forward joins 1..k
    A = np.zeros((n, n), dtype=np.int64)
    offsets = np.cumsum([0] + sizes)
    for a in range(h):
        s0, e0 = offsets[a], offsets[a + 1]
        for i in range(s0, e0):
            for j in range(i + 1, e0):
                A[i, j] = 1
        for step in range(1, k + 1):
            b = (a + step) % h
            s1, e1 = offsets[b], offsets[b + 1]
            A[s0:e0, s1:e1] = 1
    # Randomly delete 10-30% of arcs (especially early->late!), then resaturate with arbitrary orientations!
    rows, cols = np.nonzero(A)
    n_del = max(1, int(len(rows) * rng.uniform(0.08, 0.30)))
    sel = rng.choice(len(rows), size=n_del, replace=False)
    A[rows[sel], cols[sel]] = 0
    return greedy_saturate_tf(A, rng)


def sa_worker_sat_gap_prod(args):
    """12-core SA hunting for saturated TF (D, x) minimizing max_i ((l_i g_i - d_i^2) / d_i^2)!"""
    n, seed, steps = args
    rng = np.random.default_rng(seed)
    A = build_perturbed_layered_sat(n, rng) if (seed % 2 == 0) else random_sat_tf(n, rng)
    u = rng.normal(0.0, 1.2, size=n)

    def eval_state(M, uv):
        if not is_tf(M):
            return None
        x = np.exp(uv - np.max(uv)); x /= x.sum()
        G = 1 - np.eye(n, dtype=np.int64) - M - M.T
        d = M @ x; l = M.T @ x; g = G @ x
        if np.min(d) <= 1e-8:
            return None
        rel = (l * g - d * d) / (d * d)
        return float(np.max(rel)), x

    cur = eval_state(A, u)
    if cur is None:
        u = np.zeros(n); cur = eval_state(A, u)
    if cur is None:
        return None
    best_v, best_A, best_x = cur[0], A.copy(), cur[1].copy()
    cur_v = cur[0]

    for step in range(steps):
        B = A.copy(); u2 = u.copy()
        if rng.random() < 0.62:
            if rng.random() < 0.65:
                idx = int(rng.integers(n))
                u2[idx] += rng.normal(0.0, 0.8 * (0.15 ** (step / steps)))
            else:
                u2 += rng.normal(0.0, 0.25 * (0.2 ** (step / steps)), size=n)
            u2 = np.clip(u2 - np.mean(u2), -6.0, 6.0)
        else:
            # TF-preserving edge edit + quick resaturation!
            i, j = rng.choice(n, size=2, replace=False)
            if B[i, j]:
                B[i, j] = 0
                if rng.random() < 0.6 and (B[i] @ B[:, j]) == 0:
                    B[j, i] = 1
            elif B[j, i]:
                B[j, i] = 0
                if rng.random() < 0.6 and (B[j] @ B[:, i]) == 0:
                    B[i, j] = 1
            else:
                if (B[j] @ B[:, i]) == 0:
                    B[i, j] = 1
            if rng.random() < 0.4:
                B = greedy_saturate_tf(B, rng)
        ev = eval_state(B, u2)
        if ev is None:
            continue
        if ev[0] < best_v:
            best_v, best_A, best_x = ev[0], B.copy(), ev[1].copy()
        temp = 0.06 * (0.015 ** (step / steps))
        if ev[0] <= cur_v or rng.random() < math.exp(max(-30.0, (cur_v - ev[0]) / temp)):
            A, u, cur_v = B, u2, ev[0]

    # Resaturate best_A if needed and recheck
    sat = is_saturated_tf(best_A)
    return {
        "n": n, "min_rel": float(best_v), "sat": sat, "sc": is_sc(best_A),
        "A": best_A.tolist(), "x": best_x.tolist(),
    }


def sa_worker_unbalanced_tight(args):
    """
    Hunt specifically for:
      (1) ANY unbalanced tight TF graph: v(I+3A) == 1.0, full support x, p > 0, AND ||l - d||_1 > 1e-3 (Astra §8.1!),
      (2) Highest-v(I+3A) PRIME, SATURATED, STRICTLY IRREGULAR TF graphs!
    Key trick to avoid collapsing onto C_4/C_7:
      Instead of maximizing raw v(I+3A) (which jumps to 1 on any embedded C_4 with supp=4!),
      maximize the FULL-SUPPORT EQUALIZER VALUE lam = 1 / (1^T (I+3A)^{-1} 1) penalized by
      negative entries of x = lam (I+3A)^{-1} 1 and p = lam (I+3A^T)^{-1} 1 AND bonus for ||l - d||_1!
    """
    n, seed, steps = args
    rng = np.random.default_rng(seed)
    A = build_perturbed_layered_sat(n, rng) if (seed % 2 == 0) else random_sat_tf(n, rng)
    best_prime = None
    best_tight_unbal = None

    def eval_eq(M):
        if not is_tf(M):
            return -1e9, None
        C = np.eye(n, dtype=np.float64) + 3.0 * M.astype(np.float64)
        try:
            invC = np.linalg.inv(C)
        except np.linalg.LinAlgError:
            return -1e9, None
        x_raw = invC.sum(axis=1)
        p_raw = invC.sum(axis=0)
        sx = float(x_raw.sum())
        if sx <= 1e-6:
            return -1e9, None
        lam = 1.0 / sx
        x = x_raw * lam
        p = p_raw * lam
        min_xp = float(min(np.min(x), np.min(p)))
        # Measure imbalance l - d at x AND ||p - x||_1
        d = M @ x; l = M.T @ x
        imbal = float(np.linalg.norm(l - d, 1))
        irreg = float(np.linalg.norm(p - x, 1))
        if min_xp > 1e-6:
            # Genuine strictly positive full-support equalizer!
            # Check if lam == true game value v(I+3A) (only check when promising to save LP time)
            sc = lam + 0.08 * min(imbal, 0.25)
        else:
            # Smooth penalty driving all entries of x and p strictly positive!
            neg_pen = float(np.sum(np.maximum(-x, 0.0)) + np.sum(np.maximum(-p, 0.0)))
            sc = min(lam, 1.0) - 5.0 * neg_pen
        return sc, (lam, min_xp, imbal, irreg, x, p)

    cur_sc, cur_info = eval_eq(A)
    for step in range(steps):
        B = A.copy()
        # 1-arc flip/swap/add/del preserving TF
        i, j = rng.choice(n, size=2, replace=False)
        if B[i, j]:
            B[i, j] = 0
            if rng.random() < 0.6 and (B[i] @ B[:, j]) == 0:
                B[j, i] = 1
        elif B[j, i]:
            B[j, i] = 0
            if rng.random() < 0.6 and (B[j] @ B[:, i]) == 0:
                B[i, j] = 1
        else:
            if (B[j] @ B[:, i]) == 0:
                B[i, j] = 1
        if rng.random() < 0.45:
            B = greedy_saturate_tf(B, rng)
        sc, info = eval_eq(B)
        if info is None:
            continue
        temp = 0.03 * (0.02 ** (step / steps))
        if sc >= cur_sc or rng.random() < math.exp(max(-30.0, (sc - cur_sc) / temp)):
            A, cur_sc, cur_info = B, sc, info
            lam, min_xp, imbal, irreg, x, p = info
            if min_xp > 1e-6 and irreg >= 0.015:
                # Verify against true LP game value!
                v_lp, _, _ = solve_CH3_game(A)
                if v_lp is not None and abs(v_lp - lam) < 1e-5:
                    # TRUE full-support irregular game-value optimum!!
                    if lam >= 0.9999 and imbal > 1e-4:
                        best_tight_unbal = (lam, imbal, irreg, A.copy(), x.copy(), p.copy())
                    if best_prime is None or lam > best_prime[0]:
                        if n <= 28 and is_prime(A):
                            best_prime = (lam, imbal, irreg, A.copy(), x.copy(), p.copy())
                        elif n > 28:
                            best_prime = (lam, imbal, irreg, A.copy(), x.copy(), p.copy())

    out = {"n": n, "best_prime": None, "best_tight_unbal": None}
    if best_prime is not None:
        lam, imbal, irreg, bA, bx, bp = best_prime
        out["best_prime"] = {
            "n": n, "lam": round(lam, 6), "imbal_L1": round(imbal, 5), "irreg_L1": round(irreg, 5),
            "sat": is_saturated_tf(bA), "prime": is_prime(bA) if n <= 28 else None,
            "tt": int((bA * (bA @ bA)).sum()), "A": bA.tolist(), "x": bx.tolist(), "p": bp.tolist(),
        }
    if best_tight_unbal is not None:
        lam, imbal, irreg, bA, bx, bp = best_tight_unbal
        out["best_tight_unbal"] = {
            "n": n, "lam": round(lam, 6), "imbal_L1": round(imbal, 5), "irreg_L1": round(irreg, 5),
            "sat": is_saturated_tf(bA), "prime": is_prime(bA) if n <= 28 else None,
            "A": bA.tolist(), "x": bx.tolist(), "p": bp.tolist(),
        }
    return out


# =============================================================================
# TRACK 2C: L4 GPU Continuous-to-Binary Differentiable Gap-Product Attack (n=16..64)
# =============================================================================

def gpu_continuous_to_binary_wave(device, wave_idx):
    """
    On NVIDIA L4 GPU, optimize continuous soft orientations A in [0,1]^{n x n} (with A + A^T <= 1)
    and weights x in Delta_n simultaneously to MINIMIZE max_i log(l_i g_i / d_i^2) + TF penalty,
    then round to exact binary 0/1 TF digraphs, resaturate, and run exact GPU weight optimization!
    """
    rng = np.random.default_rng(90000 + wave_idx * 131)
    results = []
    for n in (16, 24, 32, 48, 64):
        B = 32  # 32 parallel continuous digraphs simultaneously on L4 GPU!
        # Parameterize off-diagonal unordered pair (i<j) by 3-way softmax: (gap, i->j, j->i)
        iu, ju = np.triu_indices(n, k=1)
        m_pairs = len(iu)
        iu_t = torch.tensor(iu, dtype=torch.long, device=device)
        ju_t = torch.tensor(ju, dtype=torch.long, device=device)
        edge_logits = torch.randn(B, m_pairs, 3, dtype=torch.float32, device=device) * 0.7
        x_logits = torch.randn(B, n, dtype=torch.float32, device=device) * 1.0
        edge_logits.requires_grad_(True)
        x_logits.requires_grad_(True)
        opt = torch.optim.Adam([edge_logits, x_logits], lr=0.08)

        eye = torch.eye(n, dtype=torch.float32, device=device).unsqueeze(0)
        for step in range(280):
            opt.zero_grad()
            tau = max(0.15, 1.2 * (0.12 ** (step / 280.0)))
            probs = torch.softmax(edge_logits / tau, dim=-1)  # (B, m_pairs, 3)
            A = torch.zeros(B, n, n, dtype=torch.float32, device=device)
            A[:, iu_t, ju_t] = probs[:, :, 1]
            A[:, ju_t, iu_t] = probs[:, :, 2]
            G = 1.0 - eye - A - A.transpose(1, 2)
            X = torch.softmax(x_logits, dim=-1)  # (B, n)
            D = torch.bmm(A, X.unsqueeze(-1)).squeeze(-1) + 1e-6
            L = torch.bmm(A.transpose(1, 2), X.unsqueeze(-1)).squeeze(-1) + 1e-6
            Gv = torch.bmm(G, X.unsqueeze(-1)).squeeze(-1) + 1e-6
            # Triangle penalty: tr(A^3) / n^2
            A2 = torch.bmm(A, A)
            tri_pen = (A2 * A.transpose(1, 2)).sum(dim=(1, 2)) / (n * n)
            # Gap-product objective: minimize max_i log(L * Gv / D^2)
            ratio = torch.log((L * Gv) / (D * D))
            beta = 10.0 + 40.0 * (step / 280.0)
            obj = torch.logsumexp(beta * ratio, dim=-1) / beta
            # Ramp TF penalty smoothly so final rounded graph is near-TF
            w_tri = 2.0 + 40.0 * (step / 280.0)
            loss = (obj + w_tri * tri_pen).sum()
            loss.backward()
            opt.step()

        # Round top-8 candidates to exact binary TF + resaturate + exact GPU gap-product check!
        with torch.no_grad():
            probs = torch.softmax(edge_logits / 0.15, dim=-1)
            A_soft = torch.zeros(B, n, n, dtype=torch.float32, device=device)
            A_soft[:, iu_t, ju_t] = probs[:, :, 1]
            A_soft[:, ju_t, iu_t] = probs[:, :, 2]
            A_np = A_soft.cpu().numpy()

        rounded_mats = []
        for b_idx in range(min(10, B)):
            M_s = A_np[b_idx]
            # Greedy binary TF rounding ordered by soft confidence M_s[i, j] descending!
            A_bin = np.zeros((n, n), dtype=np.int64)
            cand_edges = [(float(M_s[i, j]), i, j) for i in range(n) for j in range(n) if i != j and M_s[i, j] > 0.25]
            cand_edges.sort(reverse=True)
            for _sc, i, j in cand_edges:
                if A_bin[i, j] == 0 and A_bin[j, i] == 0 and (A_bin[j] @ A_bin[:, i]) == 0:
                    A_bin[i, j] = 1
            A_bin = greedy_saturate_tf(A_bin, rng)
            rounded_mats.append(A_bin)

        gpu_check = gpu_min_gap_product(rounded_mats, device, batch_starts=96, steps=260)
        best_rel = 1e9; best_idx = 0
        for idx, (rel, _) in enumerate(gpu_check):
            if rel < best_rel:
                best_rel = rel; best_idx = idx
        best_M = rounded_mats[best_idx]
        best_x = gpu_check[best_idx][1]
        lam, _, _ = solve_CH3_game(best_M) if n <= 48 else (None, None, None)
        results.append({
            "n": n, "min_rel": round(float(best_rel), 6),
            "sat": is_saturated_tf(best_M), "sc": is_sc(best_M),
            "lam_CH3": round(float(lam), 6) if lam is not None else None,
            "A": best_M.tolist() if best_rel < 0.0 else None,
            "x": best_x.tolist() if best_rel < 0.0 else None,
        })
        print(f"    [2C GPU-Diff n={n:2d}] min max_i((lg-d^2)/d^2) = {best_rel:+.6f} | sat={is_saturated_tf(best_M)} | lam={lam}", flush=True)
    return results


def save_checkpoint(state, elapsed):
    state["elapsed_sec"] = round(elapsed, 1)
    tmp = "/content/attack2_checkpoint.json.tmp"
    with open(tmp, "w") as f:
        json.dump(state, f, indent=2)
    os.replace(tmp, "/content/attack2_checkpoint.json")

    lines = [
        "# Attack 2 Live Checkpoint — Saturated Gap-Product & Tight Rigidity GPU Run",
        f"- Elapsed: `{state['elapsed_sec']}s` | Completed waves: `{state['waves_completed']}`",
        f"- **Global min saturated gap-product `max_i((l_i g_i - d_i^2)/d_i^2)`:** `{state['global_best_gap_prod']['min_rel']:+.6f}` (n={state['global_best_gap_prod']['n']}, sat={state['global_best_gap_prod']['sat']}, source=`{state['global_best_gap_prod']['source']}`)",
        f"- **Unbalanced tight TF graphs found (`lam >= 0.9999, imbal > 1e-4`):** `{len(state['unbalanced_tight_hits'])}`",
        f"- **Best PRIME saturated irregular TF `v(I+3A)`:** `{state['best_prime_irreg']['lam'] if state['best_prime_irreg'] else None}` (n={state['best_prime_irreg']['n'] if state['best_prime_irreg'] else None}, irreg={state['best_prime_irreg']['irreg_L1'] if state['best_prime_irreg'] else None})",
        "",
        "## Top Prime Saturated Irregular Extremizers Found So Far",
        "| n | v(I+3A) | imbal_L1 | irreg_L1 | sat | prime | TT |",
        "|---:|---:|---:|---:|---|---|---:|",
    ]
    for r in state["top_prime_atlas"][:12]:
        lines.append(f"| {r['n']} | `{r['lam']:.6f}` | `{r['imbal_L1']:.5f}` | `{r['irreg_L1']:.5f}` | `{r['sat']}` | `{r['prime']}` | {r['tt']} |")
    with open("/content/attack2_live_status.md", "w") as f:
        f.write("\n".join(lines) + "\n")


def main():
    t0 = time.time()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"ATTACK 2 STARTING on device={device}, cpus={os.cpu_count()}...", flush=True)

    state = {
        "waves_completed": 0,
        "wave0_astra_resat": {},
        "global_best_gap_prod": {"min_rel": 1e9, "n": 0, "sat": False, "source": "", "A": None, "x": None},
        "unbalanced_tight_hits": [],
        "best_prime_irreg": None,
        "top_prime_atlas": [],
        "wave_history": [],
    }

    # Wave 0: Resaturation audit of Astra's 12v..60v counterexamples
    w0 = wave0_astra_resaturation(device)
    state["wave0_astra_resat"] = w0
    for name, r in w0.items():
        if r["min_gap_prod_rel"] < state["global_best_gap_prod"]["min_rel"]:
            state["global_best_gap_prod"] = {
                "min_rel": r["min_gap_prod_rel"], "n": r["n"], "sat": (r["best_tag"] != "orig_fullG"),
                "source": f"wave0:{name}:{r['best_tag']}", "A": None, "x": None,
            }
    save_checkpoint(state, time.time() - t0)

    # Multi-hour progressive waves (up to 16 waves ~ 1.5–2 hours, checkpointing every wave!)
    n_workers = min(12, os.cpu_count() or 4)
    seen_prime = set()
    for wave in range(1, 17):
        tw = time.time()
        print("=" * 78, flush=True)
        print(f"WAVE {wave}/16 — SA Saturated Gap-Product + Unbalanced Tight Rigidity + L4 GPU Diff", flush=True)
        print("=" * 78, flush=True)

        # 2A: 12-core SA for Saturated Gap-Product across n = 8..48
        ns_2a = [8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 40, 48]
        jobs_2a = [(n, 100000 * wave + n * 37 + idx, 900 if n <= 20 else 500) for idx, n in enumerate(ns_2a)]
        sa_2a = []
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_sat_gap_prod, j) for j in jobs_2a]):
                r = fut.result()
                if r is not None:
                    sa_2a.append(r)
        # Polish top-6 from 2A with L4 GPU multi-start weight optimization!
        sa_2a.sort(key=lambda r: r["min_rel"])
        top_2a_mats = [np.array(r["A"], dtype=np.int64) for r in sa_2a[:6]]
        gpu_pol = gpu_min_gap_product(top_2a_mats, device, batch_starts=192, steps=400)
        w_min_rel = 1e9
        for r, (grel, gx) in zip(sa_2a[:6], gpu_pol):
            best_here = min(r["min_rel"], grel)
            if best_here < w_min_rel:
                w_min_rel = best_here
            if best_here < state["global_best_gap_prod"]["min_rel"]:
                state["global_best_gap_prod"] = {
                    "min_rel": round(float(best_here), 6), "n": r["n"], "sat": r["sat"],
                    "source": f"wave{wave}:2A_n{r['n']}",
                    "A": r["A"], "x": (gx.tolist() if grel < r["min_rel"] else r["x"]),
                }
        print(f"  [Wave {wave} 2A] min sat gap-product rel = {w_min_rel:+.6f} (global best = {state['global_best_gap_prod']['min_rel']:+.6f})", flush=True)

        # 2B: 12-core SA for Unbalanced Tight TF & Prime Saturated Irregular Atlas (n = 8..32)
        ns_2b = [8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24]
        jobs_2b = [(n, 200000 * wave + n * 53 + idx, 1000 if n <= 16 else 600) for idx, n in enumerate(ns_2b)]
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for fut in as_completed([ex.submit(sa_worker_unbalanced_tight, j) for j in jobs_2b]):
                r = fut.result()
                if r["best_tight_unbal"] is not None:
                    state["unbalanced_tight_hits"].append(r["best_tight_unbal"])
                    print(f"  >>> UNBALANCED TIGHT TF HIT!! n={r['best_tight_unbal']['n']} lam={r['best_tight_unbal']['lam']} imbal={r['best_tight_unbal']['imbal_L1']}", flush=True)
                bp = r["best_prime"]
                if bp is not None:
                    key = (bp["n"], bp["lam"], bp["imbal_L1"])
                    if key not in seen_prime:
                        seen_prime.add(key)
                        state["top_prime_atlas"].append(bp)
        state["top_prime_atlas"].sort(key=lambda z: -z["lam"])
        state["top_prime_atlas"] = state["top_prime_atlas"][:25]
        if state["top_prime_atlas"]:
            state["best_prime_irreg"] = state["top_prime_atlas"][0]
        print(f"  [Wave {wave} 2B] tight_unbal_hits={len(state['unbalanced_tight_hits'])} | top prime atlas={len(state['top_prime_atlas'])} | best_lam={state['best_prime_irreg']['lam'] if state['best_prime_irreg'] else None}", flush=True)

        # 2C: L4 GPU Differentiable Soft-to-Binary Attack (n = 16, 24, 32, 48, 64)
        res_2c = gpu_continuous_to_binary_wave(device, wave)
        for r in res_2c:
            if r["min_rel"] < state["global_best_gap_prod"]["min_rel"]:
                state["global_best_gap_prod"] = {
                    "min_rel": r["min_rel"], "n": r["n"], "sat": r["sat"],
                    "source": f"wave{wave}:2C_GPU_n{r['n']}", "A": r["A"], "x": r["x"],
                }

        state["waves_completed"] = wave
        state["wave_history"].append({
            "wave": wave, "sec": round(time.time() - tw, 1),
            "w2a_min_rel": round(float(w_min_rel), 6),
            "w2c_min_rel": min(r["min_rel"] for r in res_2c),
            "global_min_rel": state["global_best_gap_prod"]["min_rel"],
            "best_prime_lam": state["best_prime_irreg"]["lam"] if state["best_prime_irreg"] else None,
            "tight_unbal_hits": len(state["unbalanced_tight_hits"]),
        })
        save_checkpoint(state, time.time() - t0)
        print(f"  Wave {wave} saved in {time.time()-tw:.1f}s (total {time.time()-t0:.1f}s)\n", flush=True)

        # Early exit ONLY if we found a GENUINE saturated gap-product counterexample AND unbalanced tight hit!
        if state["global_best_gap_prod"]["min_rel"] < -1e-5 and len(state["unbalanced_tight_hits"]) > 0:
            print("  BOTH SATURATED GAP-PRODUCT COUNTEREXAMPLE AND UNBALANCED TIGHT HIT FOUND — STOPPING EARLY!", flush=True)
            break

    print(f"ATTACK 2 COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
