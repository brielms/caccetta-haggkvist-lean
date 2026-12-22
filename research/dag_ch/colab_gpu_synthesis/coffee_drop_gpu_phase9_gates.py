#!/usr/bin/env python3
"""
Phase 9 — Three Surgical Proof-Weapon Gates on Colab Tesla T4 GPU (~2.5 min):
  GATE A: Adversarial DD-SNC & alpha-DD-SNC hunt (n = 16..72, unrestricted & triangle-free,
          GPU-batched SA + exact HiGHS LP minimax verification).
  GATE B: Astra #2 Section 7 test on PRIME saturated rising C_t configurations (n = 8..18):
          exact HiGHS LP check of min(M(A,x)-beta(A,x), M(A^T,p)-beta(A^T,p)) <= 0,
          calibrated first to Astra #2 §6's 11v non-prime witness (1598, 1586, 2880 / 646^2).
  GATE C: Coffee Drop (VSG-Tri & VSG-Tri-CX) irregular (sigma^2 > 0) GPU stress + dual/anatomy
          extraction at n = 10, 14, 16 (finite + continuum K_bar_infty).
"""
import json
import math
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import torch
import torch.nn.functional as F

torch.set_default_dtype(torch.float64)


# ============================================================================
# EXACT LP HELPERS (SciPy HiGHS)
# ============================================================================

def game_value_lp(K):
    """Exact max_{x in Delta} min_i (K x)_i via HiGHS. Returns (val, x)."""
    n = K.shape[0]
    # maximize v s.t. K x - v 1 >= 0, sum x = 1, x >= 0
    # linprog minimizes -v
    c = np.zeros(n + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-K, np.ones((n, 1))])
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0.0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return None, None
    return float(res.x[-1]), res.x[:n]


def is_prime_digraph(A):
    """Exact O(n^3) check whether oriented graph A (n x n binary, 0 diag) is prime (no nontrivial proper module)."""
    n = A.shape[0]
    if n <= 3:
        return True
    # A subset M (2 <= |M| <= n-1) is a module iff for all u, v in M and w not in M:
    # A[u,w] == A[v,w] and A[w,u] == A[w,v].
    # Equivalently, the smallest module containing any pair {u, v} (u != v) has size < n!
    for u in range(n):
        for v in range(u + 1, n):
            in_M = np.zeros(n, dtype=bool)
            in_M[u] = True
            in_M[v] = True
            queue = [u, v]
            # Wait: closure of {u,v} under splitter addition:
            # w not in M splits M if w does not have identical (A[x,w], A[w,x]) across all x in M.
            # If w splits M, w MUST be added to M!
            changed = True
            while changed:
                changed = False
                m_idx = np.where(in_M)[0]
                if len(m_idx) == n:
                    break
                out_idx = np.where(~in_M)[0]
                # For each w in out_idx, check if A[m_idx, w] is constant and A[w, m_idx] is constant
                col = A[np.ix_(m_idx, out_idx)]
                row = A[np.ix_(out_idx, m_idx)]
                c_split = (col.min(axis=0) != col.max(axis=0))
                r_split = (row.min(axis=1) != row.max(axis=1))
                splitters = out_idx[c_split | r_split]
                if len(splitters) > 0:
                    in_M[splitters] = True
                    changed = True
            if int(in_M.sum()) < n:
                return False
    return True


def astra_hall_lps(A, x):
    """
    Exact HiGHS LPs for Astra #2 Section 4:
      F = distinct non-adjacent ordered pairs (i != k, A[i,k]=0, A[k,i]=0)
      alpha = max_{S subset E} [m(S) - m(F cap S E)]
      beta  = max_{S subset E} [m(S) - m(F cap E S)]
      M     = max 2*(sum_{E} x_i x_j s_{ij} - sum_{F} x_i x_k z_{ik})
              s.t. 0 <= s, z <= 1, s_{ij} <= z_{ik} (i->j->k, (i,k) in F), z_{ik} + z_{ki} <= 1.
    """
    n = A.shape[0]
    edges = [(i, j) for i in range(n) for j in range(n) if A[i, j] == 1]
    e_idx = {e: idx for idx, e in enumerate(edges)}
    ne = len(edges)
    gaps = [(i, k) for i in range(n) for k in range(n) if i != k and A[i, k] == 0 and A[k, i] == 0]
    g_idx = {g: idx for idx, g in enumerate(gaps)}
    ng = len(gaps)

    # Precompute 2-paths i -> j -> k with (i, k) in F
    se_pairs = []  # (edge_idx(i,j), gap_idx(i,k)) for X(S) = F cap S E
    es_pairs = []  # (edge_idx(j,k), gap_idx(i,k)) for Y(S) = F cap E S
    seen_se = set()
    seen_es = set()
    for (i, j) in edges:
        for k in range(n):
            if A[j, k] == 1 and (i, k) in g_idx:
                gi = g_idx[(i, k)]
                p1 = (e_idx[(i, j)], gi)
                if p1 not in seen_se:
                    seen_se.add(p1)
                    se_pairs.append(p1)
                p2 = (e_idx[(j, k)], gi)
                if p2 not in seen_es:
                    seen_es.add(p2)
                    es_pairs.append(p2)

    nvar = ne + ng
    c = np.zeros(nvar)
    for idx, (i, j) in enumerate(edges):
        c[idx] = -(x[i] * x[j])
    for idx, (i, k) in enumerate(gaps):
        c[ne + idx] = +(x[i] * x[k])
    bounds = [(0.0, 1.0)] * nvar

    # 1. alpha LP
    m_se = len(se_pairs)
    A_se = lil_matrix((m_se, nvar))
    for r, (ei, gi) in enumerate(se_pairs):
        A_se[r, ei] = 1.0
        A_se[r, ne + gi] = -1.0
    res_a = linprog(c, A_ub=A_se.tocsc(), b_ub=np.zeros(m_se), bounds=bounds, method="highs")
    alpha = -float(res_a.fun)

    # 2. beta LP
    m_es = len(es_pairs)
    A_es = lil_matrix((m_es, nvar))
    for r, (ei, gi) in enumerate(es_pairs):
        A_es[r, ei] = 1.0
        A_es[r, ne + gi] = -1.0
    res_b = linprog(c, A_ub=A_es.tocsc(), b_ub=np.zeros(m_es), bounds=bounds, method="highs")
    beta = -float(res_b.fun)

    # 3. M LP (same se_pairs + z_{ik} + z_{ki} <= 1 for unordered gap pairs i < k)
    ugaps = [(i, k) for (i, k) in gaps if i < k]
    m_M = m_se + len(ugaps)
    A_M = lil_matrix((m_M, nvar))
    b_M = np.zeros(m_M)
    for r, (ei, gi) in enumerate(se_pairs):
        A_M[r, ei] = 1.0
        A_M[r, ne + gi] = -1.0
    for off, (i, k) in enumerate(ugaps):
        r = m_se + off
        A_M[r, ne + g_idx[(i, k)]] = 1.0
        A_M[r, ne + g_idx[(k, i)]] = 1.0
        b_M[r] = 1.0
    res_M = linprog(c, A_ub=A_M.tocsc(), b_ub=b_M, bounds=bounds, method="highs")
    M_val = -2.0 * float(res_M.fun)
    return alpha, beta, M_val


# ============================================================================
# GATE A: ADVERSARIAL DD-SNC & alpha-DD-SNC HUNT ON GPU + EXACT LP
# ============================================================================

def eval_ddsnc_batch_gpu(A_b):
    """
    A_b: (B, n, n) float64 binary oriented adjacency on GPU (diag=0, A_ij + A_ji <= 1).
    Returns:
      min_unw_max: (B,) max_i (d^-(i) + |N^{++}(i)| - 2 d^+(i))  [violation iff < 0!]
      min_unw_gap: (B,) max_i (d^-(i) + |N^{++}_F(i)| - 2 d^+(i)) [restricted to non-neighbors F]
      tri_cnt: (B,) directed 3-cycle count (sum A * (A^2)^T) / 3
      N2_b: (B, n, n) binary second out-neighborhood indicator
    """
    B, n, _ = A_b.shape
    eye = torch.eye(n, device=A_b.device).unsqueeze(0)
    A2 = torch.bmm(A_b, A_b)
    N2 = ((A2 > 0.5) & (A_b < 0.5) & (eye < 0.5)).to(torch.float64)
    F_gap = ((A_b < 0.5) & (A_b.transpose(1, 2) < 0.5) & (eye < 0.5)).to(torch.float64)
    N2_F = N2 * F_gap
    d_out = A_b.sum(dim=2)
    d_in = A_b.sum(dim=1)
    n2_deg = N2.sum(dim=2)
    n2f_deg = N2_F.sum(dim=2)
    score_all = (d_in + n2_deg - 2.0 * d_out).amax(dim=1)
    score_gap = (d_in + n2f_deg - 2.0 * d_out).amax(dim=1)
    tri = (A_b * A2.transpose(1, 2)).sum(dim=(1, 2)) / 3.0
    return score_all, score_gap, tri, N2


def approx_game_val_gpu(K_b, iters=60, eta=0.35):
    """Fast GPU batched multiplicative-weights estimate of v(K) = max_x min_i (K x)_i."""
    B, n, _ = K_b.shape
    x = torch.full((B, n), 1.0 / n, device=K_b.device)
    y = torch.full((B, n), 1.0 / n, device=K_b.device)
    x_avg = torch.zeros_like(x)
    # Normalize scale per batch
    scale = K_b.abs().amax(dim=(1, 2)).clamp(min=1.0).view(B, 1, 1)
    Kn = K_b / scale
    for _ in range(iters):
        Kx = torch.bmm(Kn, x.unsqueeze(2)).squeeze(2)
        y = y * torch.exp(-eta * Kx)
        y = y / y.sum(dim=1, keepdim=True).clamp(min=1e-30)
        yK = torch.bmm(y.unsqueeze(1), Kn).squeeze(1)
        x = x * torch.exp(+eta * yK)
        x = x / x.sum(dim=1, keepdim=True).clamp(min=1e-30)
        x_avg = x_avg + x
    x_avg = x_avg / iters
    vals = torch.bmm(K_b, x_avg.unsqueeze(2)).squeeze(2).amin(dim=1)
    return vals


def random_skewed_oriented_batch(B, n, dev, seed, tf=False):
    torch.manual_seed(seed)
    # Mix of densities, skewed out-degree biases, and layered blowup-like topologies
    A = torch.zeros((B, n, n), device=dev)
    idx = torch.arange(n, device=dev)
    tri_u = (idx.view(1, n, 1) < idx.view(1, 1, n))
    p_edge = torch.empty(B, 1, 1, device=dev).uniform_(0.25, 0.95)
    bias = torch.empty(B, n, 1, device=dev).uniform_(-1.5, 1.5)
    # Direction probability favors higher bias -> creates strong irregularity d+ != d-!
    logits = bias - bias.transpose(1, 2) + torch.randn(B, n, n, device=dev) * 0.7
    dir_fwd = (torch.rand(B, n, n, device=dev) < torch.sigmoid(logits))
    has_e = (torch.rand(B, n, n, device=dev) < p_edge) & tri_u
    fwd = has_e & dir_fwd
    bwd = has_e & (~dir_fwd)
    A = fwd.to(torch.float64) + bwd.transpose(1, 2).to(torch.float64)
    if tf:
        # Greedily break directed 3-cycles on GPU in a few passes
        for _ in range(12):
            A2 = torch.bmm(A, A)
            bad = (A > 0.5) & (A2.transpose(1, 2) > 0.5)
            if not bad.any():
                break
            # Delete a random subset of cycle arcs to avoid synchronized collapse
            drop = bad & (torch.rand(B, n, n, device=dev) < 0.45)
            A = A * (~drop).to(torch.float64)
        # Final deterministic cleanup if any remain
        for _ in range(n):
            A2 = torch.bmm(A, A)
            bad = (A > 0.5) & (A2.transpose(1, 2) > 0.5)
            if not bad.any():
                break
            # Drop first bad edge per batch element
            flat = bad.view(B, -1).to(torch.int64)
            has_b = flat.any(dim=1)
            pos = flat.argmax(dim=1)
            bi = torch.where(has_b)[0]
            pi = pos[has_b]
            A[bi, pi // n, pi % n] = 0.0
    return A


def run_gate_a(dev):
    print("\n" + "=" * 78, flush=True)
    print("GATE A: ADVERSARIAL DD-SNC & alpha-DD-SNC HUNT (n = 16..72, GPU SA + HiGHS LP)", flush=True)
    print("=" * 78, flush=True)
    results = {}
    for tf_mode in [False, True]:
        tag = "TF-ORIENTED" if tf_mode else "ANY-ORIENTED"
        print(f"\n--- {tag} ---", flush=True)
        for n in [16, 24, 36, 52, 72]:
            B = 256 if n <= 36 else 128
            A = random_skewed_oriented_batch(B, n, dev, seed=(1000 if tf_mode else 2000) + n, tf=tf_mode)
            sc_all, sc_gap, tri, N2 = eval_ddsnc_batch_gpu(A)
            # Objective to MINIMIZE: sc_all (unweighted DD-SNC margin) and also run a second half maximizing weighted LP val
            # Split batch: first half optimizes unweighted DD-SNC margin; second half optimizes weighted LP val (via MWU)
            half = B // 2
            best_A = A.clone()
            # Unweighted objective for first half: min max_i (d_in + n2 - 2 d_out) + 0.02 * mean_top3
            def score_unw(Ab):
                eye = torch.eye(n, device=dev).unsqueeze(0)
                A2 = torch.bmm(Ab, Ab)
                N2_ = ((A2 > 0.5) & (Ab < 0.5) & (eye < 0.5)).to(torch.float64)
                vec = Ab.sum(dim=1) + N2_.sum(dim=2) - 2.0 * Ab.sum(dim=2)
                top3 = torch.topk(vec, k=min(4, n), dim=1).values
                return top3[:, 0] + 0.05 * top3.mean(dim=1)

            def score_wlp(Ab):
                eye = torch.eye(n, device=dev).unsqueeze(0)
                A2 = torch.bmm(Ab, Ab)
                N2_ = ((A2 > 0.5) & (Ab < 0.5) & (eye < 0.5)).to(torch.float64)
                # Violation if v(2A - A^T - N2) > 0, so minimize -v(2A - A^T - N2)
                K = 2.0 * Ab - Ab.transpose(1, 2) - N2_
                return -approx_game_val_gpu(K, iters=35, eta=0.4)

            cur_u = score_unw(A[:half])
            cur_w = score_wlp(A[half:])
            steps = 220 if n <= 36 else 140
            for st in range(steps):
                temp = 0.6 * (1.0 - st / steps) + 0.02
                # Propose 1 random pair mutation (u != v): cycle state among {0, u->v, v->u}
                prop = A.clone()
                u = torch.randint(0, n, (B,), device=dev)
                v = (u + torch.randint(1, n, (B,), device=dev)) % n
                mode = torch.randint(0, 3, (B,), device=dev)
                bi = torch.arange(B, device=dev)
                prop[bi, u, v] = (mode == 1).to(torch.float64)
                prop[bi, v, u] = (mode == 2).to(torch.float64)
                if tf_mode:
                    # Reject mutations creating a directed 3-cycle:
                    # Adding u->v creates 3-cycle iff (v->w->u) exists, i.e., (A^2)[v,u] > 0 (using old A since u,v edge doesn't help v->w->u)
                    A2_p = torch.bmm(prop, prop)
                    has_tri = ((prop * A2_p.transpose(1, 2)).sum(dim=(1, 2)) > 0.5)
                else:
                    has_tri = torch.zeros(B, dtype=torch.bool, device=dev)

                new_u = score_unw(prop[:half])
                du = new_u - cur_u
                acc_u = (~has_tri[:half]) & ((du <= 0) | (torch.rand(half, device=dev) < torch.exp(-du / temp)))
                A[:half] = torch.where(acc_u.view(half, 1, 1), prop[:half], A[:half])
                cur_u = torch.where(acc_u, new_u, cur_u)

                new_w = score_wlp(prop[half:])
                dw = new_w - cur_w
                acc_w = (~has_tri[half:]) & ((dw <= 0) | (torch.rand(B - half, device=dev) < torch.exp(-dw / (temp * 0.08))))
                A[half:] = torch.where(acc_w.view(B - half, 1, 1), prop[half:], A[half:])
                cur_w = torch.where(acc_w, new_w, cur_w)

            # Final exact evaluation on all B candidates + exact HiGHS LP on top-12 weighted candidates!
            sc_all, sc_gap, tri, N2 = eval_ddsnc_batch_gpu(A)
            min_unw = float(sc_all.amin().item())
            min_unw_gap = float(sc_gap.amin().item())
            # Rank all B by GPU MWU value of K = 2A - A^T - N2
            K_all = 2.0 * A - A.transpose(1, 2) - N2
            mwu_v = approx_game_val_gpu(K_all, iters=80, eta=0.35)
            top_idx = torch.topk(mwu_v, k=min(12, B)).indices.cpu().numpy()
            A_cpu = A.cpu().numpy()
            N2_cpu = N2.cpu().numpy()
            best_lp = -1e9
            best_alpha_lp = {}
            best_deg_info = None
            for idx_b in top_idx:
                Ab = A_cpu[idx_b]
                N2b = N2_cpu[idx_b]
                K1 = 2.0 * Ab - Ab.T - N2b
                v1, x1 = game_value_lp(K1)
                if v1 is not None and v1 > best_lp:
                    best_lp = v1
                    best_deg_info = {
                        "edges": int(Ab.sum()),
                        "d_out_min": int(Ab.sum(1).min()),
                        "d_out_max": int(Ab.sum(1).max()),
                        "d_in_min": int(Ab.sum(0).min()),
                        "d_in_max": int(Ab.sum(0).max()),
                        "tri": int(round(float((Ab * (Ab @ Ab).T).sum() / 3.0))),
                        "supp_x": int((x1 > 1e-6).sum()),
                    }
                    # Also check alpha-DD-SNC ray across alphas on this worst candidate
                    for alp in [0.25, 0.5, 1.0, 2.0, 4.0]:
                        Ka = (1.0 + alp) * Ab - alp * Ab.T - N2b
                        va, _ = game_value_lp(Ka)
                        best_alpha_lp[str(alp)] = round(float(va), 6) if va is not None else None
            # Also check exact LP on the unweighted-best candidate
            unw_best_i = int(torch.argmin(sc_all).item())
            Ab0 = A_cpu[unw_best_i]
            N20 = N2_cpu[unw_best_i]
            v0, _ = game_value_lp(2.0 * Ab0 - Ab0.T - N20)
            if v0 is not None and v0 > best_lp:
                best_lp = v0
            viol_flag = "VIOLATION!!!" if (min_unw < -0.5 or best_lp > 1e-6) else "PASS (0 viol)"
            print(
                f"  [{tag:12s} n={n:2d}] unw_min_max={min_unw:+.1f} (gap_only={min_unw_gap:+.1f}) | "
                f"exact_LP_max v(2A-A^T-N2)={best_lp:+.6f} | {viol_flag} | info={best_deg_info}",
                flush=True,
            )
            if best_alpha_lp:
                print(f"      alpha-ray on worst LP graph: {best_alpha_lp}", flush=True)
            results[f"{tag}_n{n}"] = {
                "unw_min_max": min_unw,
                "unw_min_gap": min_unw_gap,
                "exact_lp_max": best_lp,
                "alpha_ray": best_alpha_lp,
                "info": best_deg_info,
            }
            if best_lp > 1e-6 or min_unw < -0.5:
                # Save witness immediately!
                results[f"{tag}_n{n}_WITNESS_A"] = A_cpu[top_idx[0] if best_lp > 1e-6 else unw_best_i].astype(int).tolist()
    return results


# ============================================================================
# GATE B: ASTRA #2 SECTION 7 ON PRIME SATURATED RISING C_t CONFIGURATIONS
# ============================================================================

def saturate_tf(A, rng):
    """Greedily add legal arcs preserving oriented + triangle-free until arc-maximal."""
    n = A.shape[0]
    A = A.copy()
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
    rng.shuffle(pairs)
    for (i, j) in pairs:
        if A[i, j] == 1 or A[j, i] == 1:
            continue
        # Adding i->j creates a triangle iff there exists k with j->k->i, i.e., (A[j] & A[:, i]).any()
        if not np.any((A[j] == 1) & (A[:, i] == 1)):
            A[i, j] = 1
    return A


def build_astra_s6_witness():
    """Exact 11v non-prime witness C_4[C_8^{1,3}, 1, 1, 1] from Astra #2 Section 6."""
    n = 11
    A = np.zeros((n, n), dtype=int)
    # Block 0: vertices 0..7 as C_8^{1,3}
    for i in range(8):
        A[i, (i + 1) % 8] = 1
        A[i, (i + 3) % 8] = 1
    # C_4 between blocks B0={0..7}, B1={8}, B2={9}, B3={10}
    for i in range(8):
        A[i, 8] = 1
        A[10, i] = 1
    A[8, 9] = 1
    A[9, 10] = 1
    w = np.array([20] * 8 + [167, 158, 161], dtype=float)
    x = w / w.sum()
    return A, x


def eval_rising_ct(A, t_grid=(0.5, 0.85, 1.0)):
    """
    Check if A admits positive equalizers C_t x = C_t^T p = lam 1 with rising derivative lam' = p^T(A-A^T)x > 0
    (or equivalently d^T(I+3F)d < 0). Returns best (t, lam, lam_prime, x, p) or None.
    """
    n = A.shape[0]
    I = np.eye(n)
    ones = np.ones(n)
    best = None
    for t in t_grid:
        Ct = I + (2.0 + t) * A + (1.0 - t) * A.T
        try:
            u = np.linalg.solve(Ct, ones)
            v = np.linalg.solve(Ct.T, ones)
        except np.linalg.LinAlgError:
            continue
        if np.all(u > 1e-8) and np.all(v > 1e-8):
            x = u / u.sum()
            p = v / v.sum()
            lam = 1.0 / u.sum()
            # Verify exact equalizer residual
            if np.max(np.abs(Ct @ x - lam)) > 1e-7 or np.max(np.abs(Ct.T @ p - lam)) > 1e-7:
                continue
            lam_p = float(p @ (A - A.T) @ x)
            if lam_p > 1e-7:
                if best is None or lam_p > best[2]:
                    best = (t, lam, lam_p, x, p)
    return best


def run_gate_b():
    print("\n" + "=" * 78, flush=True)
    print("GATE B: ASTRA #2 SECTION 7 ON PRIME SATURATED RISING C_t CONFIGURATIONS", flush=True)
    print("=" * 78, flush=True)
    # 1. Calibrate on Astra #2 Section 6 exact 11v witness!
    A11, x11 = build_astra_s6_witness()
    a11, b11, M11 = astra_hall_lps(A11, x11)
    scale = 646.0 ** 2
    print(
        f"  [CALIBRATION 11v Astra S6] prime={is_prime_digraph(A11)} | "
        f"alpha*646^2={a11*scale:.2f} (exp 1598), beta*646^2={b11*scale:.2f} (exp 1586), M*646^2={M11*scale:.2f} (exp 2880)",
        flush=True,
    )
    assert abs(a11 * scale - 1598.0) < 1e-4 and abs(b11 * scale - 1586.0) < 1e-4 and abs(M11 * scale - 2880.0) < 1e-4

    rng = np.random.default_rng(20261221)
    out = {"calibration": {"alpha_num": a11 * scale, "beta_num": b11 * scale, "M_num": M11 * scale}}
    prime_rising = 0
    prime_both_gt = 0
    best_both_margin = -1e9
    best_witness = None
    best_one_margin = -1e9
    nonprime_both_gt = 0

    # Family 1: Prime perturbations of Astra's 11v witness and other heterogeneous blow-ups (n = 11..15)
    # Family 2: Random saturated TF graphs (n = 8..16)
    candidates = []

    # Perturbed Astra-11 & 12..15 blow-ups (flip/delete/resaturate 1-3 edges to break the module!)
    for trial in range(500):
        A = A11.copy()
        # Break the 8-vertex module by deleting 1-3 random arcs touching block 0 and re-saturating
        edges = list(zip(*np.where(A == 1)))
        k_del = int(rng.integers(1, 5))
        for _ in range(k_del):
            i, j = edges[int(rng.integers(0, len(edges)))]
            A[i, j] = 0
        A = saturate_tf(A, rng)
        candidates.append(("PerturbA11", A))

    # Random saturated TF graphs across n = 8..15
    for n, count in [(8, 300), (9, 400), (10, 500), (11, 500), (12, 500), (13, 350), (14, 250)]:
        for _ in range(count):
            A = np.zeros((n, n), dtype=int)
            # Optional seed: random C_4 blowup or random partial arcs
            if rng.random() < 0.4:
                # 4-part unbalanced cycle seed, then perturb + saturate
                parts = np.array_split(np.arange(n), 4)
                for p_i in range(4):
                    for u in parts[p_i]:
                        for v in parts[(p_i + 1) % 4]:
                            if rng.random() < 0.85:
                                A[u, v] = 1
            A = saturate_tf(A, rng)
            candidates.append((f"RandSat_n{n}", A))

    checked_rising = 0
    for fam, A in candidates:
        res = eval_rising_ct(A, t_grid=(0.25, 0.5, 0.75, 0.95, 1.0))
        if res is None:
            continue
        checked_rising += 1
        t, lam, lam_p, x, p = res
        prime = is_prime_digraph(A)
        a_f, b_f, M_f = astra_hall_lps(A, x)
        a_r, b_r, M_r = astra_hall_lps(A.T, p)
        mf = M_f - b_f
        mr = M_r - b_r
        m_both = min(mf, mr)
        if not prime:
            if m_both > 1e-9:
                nonprime_both_gt += 1
            continue
        prime_rising += 1
        best_one_margin = max(best_one_margin, max(mf, mr))
        if m_both > best_both_margin:
            best_both_margin = m_both
            best_witness = {
                "fam": fam,
                "n": int(A.shape[0]),
                "t": t,
                "lam": lam,
                "lam_p": lam_p,
                "M_f": M_f,
                "beta_f": b_f,
                "alpha_f": a_f,
                "M_r": M_r,
                "beta_r": b_r,
                "alpha_r": a_r,
                "min_M_minus_beta": m_both,
                "A": A.tolist(),
                "x": x.tolist(),
                "p": p.tolist(),
            }
        if m_both > 1e-9:
            prime_both_gt += 1

    print(
        f"  [GATE B SUMMARY] total_cand={len(candidates)} | rising_eq={checked_rising} | "
        f"nonprime_both(M>beta)={nonprime_both_gt} | PRIME_rising={prime_rising} | "
        f"PRIME_BOTH(M>beta)={prime_both_gt}",
        flush=True,
    )
    if best_witness is not None:
        bw = best_witness
        print(
            f"  [BEST PRIME RISING] fam={bw['fam']} n={bw['n']} t={bw['t']} lam={bw['lam']:.6f} lam'={bw['lam_p']:.6f}\n"
            f"      FWD: M={bw['M_f']:.6f} beta={bw['beta_f']:.6f} (M-beta={bw['M_f']-bw['beta_f']:+.6f}) alpha={bw['alpha_f']:.6f}\n"
            f"      REV: M={bw['M_r']:.6f} beta={bw['beta_r']:.6f} (M-beta={bw['M_r']-bw['beta_r']:+.6f}) alpha={bw['alpha_r']:.6f}\n"
            f"      min(M_f-b_f, M_r-b_r) = {bw['min_M_minus_beta']:+.8f}",
            flush=True,
        )
    out.update({
        "total_cand": len(candidates),
        "checked_rising": checked_rising,
        "nonprime_both_gt": nonprime_both_gt,
        "prime_rising": prime_rising,
        "prime_both_gt": prime_both_gt,
        "best_both_margin": best_both_margin,
        "best_one_margin": best_one_margin,
        "best_witness": best_witness,
    })
    return out


# ============================================================================
# GATE C: COFFEE DROP (VSG-Tri / VSG-Tri-CX) IRREGULAR GPU STRESS & ANATOMY
# ============================================================================

def params_to_exact_g(tx, tg, targets, continuum=False):
    B, n = tx.shape
    x = F.softmax(tx, dim=-1)
    eye = torch.eye(n, device=tx.device).unsqueeze(0)
    sym = 0.5 * (tg + tg.transpose(-1, -2))
    G0 = torch.sigmoid(sym) * (1.0 - eye)
    s2 = (x * x).sum(dim=-1)
    g0 = torch.einsum("bi,bij,bj->b", x, G0, x)
    max_off = (1.0 - s2 - 1e-6).clamp(min=1e-5)
    if continuum:
        g_tgt = torch.minimum((targets - s2).clamp(min=1e-5), max_off)
    else:
        g_tgt = torch.minimum(targets, max_off).clamp(min=1e-5)
    t_dn = (g_tgt / g0.clamp(min=1e-12)).clamp(0.0, 1.0)
    G_dn = G0 * t_dn.view(B, 1, 1)
    t_up = ((g_tgt - g0) / (max_off - g0).clamp(min=1e-12)).clamp(0.0, 1.0)
    G_up = G0 + t_up.view(B, 1, 1) * ((1.0 - eye) - G0)
    G = torch.where((g0 >= g_tgt).view(B, 1, 1), G_dn, G_up) * (1.0 - eye)
    return G, x


def eval_vsg_tri_detailed(G, x, U_raw, dist_mask, inc_cx=False, e0_raw=None, continuum=False):
    B, n = x.shape
    eye = torch.eye(n, device=G.device).unsqueeze(0)
    W_off = (1.0 - eye - G).clamp(min=0.0)
    d = torch.einsum("bij,bj->bi", G, x) + (x if continuum else 0.0)
    g = (x * d).sum(dim=-1)
    sig2 = (x * (d - g.unsqueeze(-1)) ** 2).sum(dim=-1)
    U_sk = 0.5 * (U_raw - U_raw.transpose(1, 2))
    U_unit = U_sk / U_sk.norm(dim=-1, keepdim=True).clamp(min=1e-12)
    V = U_unit * W_off.unsqueeze(-1)
    divV = torch.einsum("bkic,bi->bkc", V, x)
    div_e = torch.einsum("bk,bkc,bkc->b", x, divV, divV)
    dot_ijk = torch.einsum("bijc,bjkc->bijk", U_unit, U_unit)
    curl_sq = 3.0 + 2.0 * (dot_ijk + dot_ijk.permute(0, 2, 3, 1) + dot_ijk.permute(0, 3, 1, 2))
    w_tri = (x[:, :, None, None] * x[:, None, :, None] * x[:, None, None, :] *
             W_off[:, :, :, None] * W_off[:, None, :, :] * W_off[:, :, None, :] * dist_mask.unsqueeze(0))
    curl_e = (1.0 / 6.0) * (w_tri * (curl_sq - 1.0)).sum(dim=(1, 2, 3))
    x3_term = torch.zeros_like(div_e) if continuum else (1.0 / 3.0) * (x ** 3).sum(dim=-1)
    cx_term = torch.zeros_like(div_e)
    if inc_cx:
        e0 = e0_raw / e0_raw.norm(dim=-1, keepdim=True).clamp(min=1e-12)
        proj = torch.einsum("bijc,bc->bij", V, e0)
        ddiff = d.unsqueeze(2) - d.unsqueeze(1)
        cx_term = -(1.0 / 3.0) * torch.einsum("bi,bj,bij,bij->b", x, x, proj, ddiff)
    margin = div_e + curl_e + x3_term + cx_term - (1.0 / 3.0) * (1.0 - 3.0 * g) ** 2 - (1.0 / 3.0) * sig2
    active_w = (W_off[:, :, :, None] * W_off[:, None, :, :] * W_off[:, :, None, :] > 1e-3).to(torch.float64) * dist_mask.unsqueeze(0)
    tri_viol = torch.clamp(1.0 - curl_sq, min=0.0) * active_w
    tight_tri_frac = ((curl_sq < 1.05).to(torch.float64) * active_w).sum(dim=(1, 2, 3)) / active_w.sum(dim=(1, 2, 3)).clamp(min=1.0)
    return margin, g, sig2, tri_viol, div_e, curl_e, x3_term, cx_term, tight_tri_frac


def run_gate_c(dev):
    print("\n" + "=" * 78, flush=True)
    print("GATE C: COFFEE DROP (VSG-Tri-CX) IRREGULAR (sigma^2 >= 0.002) GPU STRESS & ANATOMY", flush=True)
    print("=" * 78, flush=True)
    out = {}
    for continuum in [False, True]:
        ctag = "CONT-Kbar" if continuum else "FINITE"
        for n in [10, 14, 16]:
            B = 192 if n <= 14 else 128
            r = min(n, 8)
            torch.manual_seed((9600 if not continuum else 9700) + n)
            # Push directly into the supercritical / near-critical gap band g in [0.27, 1/3]
            targets = torch.linspace(0.27, 1.0 / 3.0 - 1e-4, B, device=dev)
            tx = (torch.randn(B, n, device=dev) * 0.5).requires_grad_(True)
            tg = (torch.randn(B, n, n, device=dev) * 3.0).requires_grad_(True)
            U_raw = (torch.randn(B, n, n, r, device=dev)).requires_grad_(True)
            e0_raw = (torch.randn(B, r, device=dev)).requires_grad_(True)
            idx_a = torch.arange(n, device=dev)
            dist_mask = ((idx_a[:, None, None] != idx_a[None, :, None]) &
                         (idx_a[None, :, None] != idx_a[None, None, :]) &
                         (idx_a[:, None, None] != idx_a[None, None, :])).to(torch.float64)
            opt = torch.optim.Adam([tx, tg, U_raw, e0_raw], lr=0.05)
            # Force strong irregularity: half of batch requires sig2 >= 0.002, half requires sig2 >= 0.008
            sig_floor = torch.where(torch.arange(B, device=dev) < B // 2, 0.002, 0.008).to(torch.float64)
            for _ in range(320):
                opt.zero_grad()
                G, x = params_to_exact_g(tx, tg, targets, continuum=continuum)
                margin, g, sig2, tri_viol, *_ = eval_vsg_tri_detailed(G, x, U_raw, dist_mask, True, e0_raw, continuum)
                pen = (120.0 * (tri_viol ** 2).mean(dim=(1, 2, 3))
                       + 30.0 * tri_viol.amax(dim=(1, 2, 3)) ** 2
                       + 80.0 * torch.clamp(sig_floor - sig2, min=0.0) ** 2)
                if continuum:
                    pen = pen + 60.0 * torch.clamp(g - 1.0 / 3.0, min=0.0) ** 2
                (margin + pen).mean().backward()
                opt.step()
            with torch.no_grad():
                G, x = params_to_exact_g(tx, tg, targets, continuum=continuum)
                margin, g, sig2, tri_viol, div_e, curl_e, x3_term, cx_term, tight_frac = eval_vsg_tri_detailed(
                    G, x, U_raw, dist_mask, True, e0_raw, continuum
                )
                max_tv = tri_viol.amax(dim=(1, 2, 3))
                feas = (g <= 1.0 / 3.0 + 1e-5) & (max_tv < 2e-3) & (sig2 >= 0.0015)
                nf = int(feas.sum().item())
                if nf > 0:
                    f_idx = torch.where(feas)[0]
                    best_k = f_idx[torch.argmin(margin[feas])].item()
                    # Effective rank of U on the tightest irregular minimizer
                    U_sk = 0.5 * (U_raw[best_k] - U_raw[best_k].transpose(0, 1))
                    U_u = U_sk / U_sk.norm(dim=-1, keepdim=True).clamp(min=1e-12)
                    sv = torch.linalg.svdvals(U_u.reshape(-1, r))
                    sv_norm = (sv / sv.max().clamp(min=1e-12)).cpu().numpy()
                    eff_rank = int((sv_norm > 0.05).sum())
                    rec = {
                        "feas": nf,
                        "min_margin": float(margin[best_k].item()),
                        "g": float(g[best_k].item()),
                        "sig2": float(sig2[best_k].item()),
                        "div_e": float(div_e[best_k].item()),
                        "curl_e": float(curl_e[best_k].item()),
                        "x3_term": float(x3_term[best_k].item()),
                        "cx_term": float(cx_term[best_k].item()),
                        "rhs_cost": float((1.0 / 3.0) * (1.0 - 3.0 * g[best_k].item()) ** 2 + (1.0 / 3.0) * sig2[best_k].item()),
                        "tight_tri_frac": float(tight_frac[best_k].item()),
                        "eff_rank_U": eff_rank,
                        "max_tri_viol": float(max_tv[best_k].item()),
                    }
                    print(
                        f"  [{ctag:9s} VSG-Tri-CX n={n:2d}] feas={nf:3d}/{B} | min={rec['min_margin']:+.6f} | "
                        f"g={rec['g']:.4f} sig2={rec['sig2']:.5f} | div={rec['div_e']:.5f} curl={rec['curl_e']:.5f} "
                        f"cx={rec['cx_term']:+.5f} rhs={rec['rhs_cost']:.5f} | tightTri={rec['tight_tri_frac']*100:.1f}% rank={eff_rank}",
                        flush=True,
                    )
                    out[f"{ctag}_n{n}"] = rec
                else:
                    print(f"  [{ctag:9s} VSG-Tri-CX n={n:2d}] feas=0", flush=True)
    return out


def main():
    t0 = time.time()
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU"
    print(f"[PHASE 9] Device={name}, FP64 enabled", flush=True)
    res = {}
    res["gate_b"] = run_gate_b()
    res["gate_a"] = run_gate_a(dev)
    res["gate_c"] = run_gate_c(dev)
    res["elapsed_sec"] = round(time.time() - t0, 2)
    with open("/content/coffee_drop_phase9_results.json", "w") as f:
        json.dump(res, f, indent=2)
    print(f"\nPHASE 9 COMPLETE in {time.time() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
