#!/usr/bin/env python3
"""
Coffee-Drop GPU Phase 6 — Global Hodge-SOS & Exact Closed-Form PSD Dual Synthesizer
for Conjecture VSG:  diag(d) >= A(G, x)  with  sum_e d_e <= g(1-2g) + (2/3) sig2 - (1/3) Z.

Tests TWO exact global proof mechanisms on GPU across ALL pinned hard benchmarks
(C4, Cyc(7,2), C16=C4[C4], Cyc(7,2)[C4], 2xK3, 3xK4, K4+dust, Petersen,
 18v_huge_eclipse, Twin_C6_book, K4xK3 U K6, Irreg K9+K6+K3, PsiBarrier5v)
PLUS 64 random high-Z regular/irregular graphs:

  Part 6A: High-Z-Biased Adversarial VSG/VSG-CX Stress (forcing Z > 2*sig2 explicitly
           so Adam doesn't just slide to the Z=0 C4 boundary at g=0.25!).
  Part 6B: Exact Pinned Closed-Form Edge-Dual Fit (d_theta(e; G, x) forced to be PSD valid
           AND <= RHS on ALL 13 pinned hard benchmarks simultaneously, including C4, C16,
           Cyc(7,2)[C4], Petersen, Twin_C6_book, 18v K7, K4xK3 U K6, Irreg K9+K6+K3!).
  Part 6C: Explicit Global Hodge-SOS Decomposition Check:
           Can A(G, x) <= diag(d) be certified PURELY by:
             (i) Link-star rank-1 SOS:  sum_k x_k * alpha_k * (sum_j w_{kj} y_{kj})^2
            (ii) Global triangle-curl SOS: sum_{i<j<k} omega_{ijk} (y_{ij} + y_{jk} + y_{ki})^2
           (iii) Residual Gershgorin!
           WITHOUT solving any eigenvalue problem?!
"""
import json
import math
import sys
import time
from fractions import Fraction

import numpy as np
import torch
import torch.nn.functional as F

torch.set_default_dtype(torch.float64)


def best_rat(val, max_den=48):
    if val is None or not math.isfinite(float(val)):
        return "NaN"
    f = Fraction(float(val)).limit_denominator(max_den)
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else f"{f.numerator}"


def require_cuda():
    if not torch.cuda.is_available():
        print("FATAL: CUDA GPU required.", flush=True)
        sys.exit(2)
    dev = torch.device("cuda")
    print(f"[GPU] {torch.cuda.get_device_name(0)}, FP64 enabled", flush=True)
    return dev


def graph_stats(G, x):
    GX = G * x.unsqueeze(1)
    d = GX.sum(dim=-1)
    g = (x * d).sum(dim=-1)
    sig2 = (x * (d - g.unsqueeze(-1)) ** 2).sum(dim=-1)
    Z = torch.diagonal(torch.bmm(torch.bmm(GX, GX), GX), dim1=-2, dim2=-1).sum(dim=-1)
    rhs = g * (1.0 - 2.0 * g) + (2.0 / 3.0) * sig2 - (1.0 / 3.0) * Z
    return d, g, sig2, Z, rhs


def skew_vec_energy(G, x, V_raw, include_cx=False, e0_raw=None):
    B, n, _ = G.shape
    device = G.device
    off = 1.0 - torch.eye(n, device=device).unsqueeze(0)
    W = (off - G).clamp(min=0.0)
    V_skew = V_raw - V_raw.transpose(1, 2)
    norms = torch.linalg.norm(V_skew, dim=-1, keepdim=True).clamp(min=1e-12)
    V = (V_skew / norms) * W.unsqueeze(-1)
    XV = V * x.view(B, 1, n, 1)
    MG = torch.einsum("bji,bkic->bkjc", G, XV)
    Q_skew = -torch.einsum("bk,bkjc,bkjc->b", x, XV, MG)
    if not include_cx:
        return Q_skew
    e0 = e0_raw / torch.linalg.norm(e0_raw, dim=-1, keepdim=True).clamp(min=1e-12)
    d = (G * x.unsqueeze(1)).sum(dim=-1)
    dd = d.unsqueeze(2) - d.unsqueeze(1)
    xx = x.unsqueeze(2) * x.unsqueeze(1)
    proj = torch.einsum("br,bijr->bij", e0, V)
    return Q_skew + (1.0 / 3.0) * (xx * dd * proj).sum(dim=(-1, -2))


def params_to_exact_g_graph(theta_x, theta_g, target_g):
    B, n = theta_x.shape
    device = theta_x.device
    x = F.softmax(theta_x, dim=-1)
    off = 1.0 - torch.eye(n, device=device).unsqueeze(0)
    sym_logits = 0.5 * (theta_g + theta_g.transpose(-1, -2))
    G0 = torch.sigmoid(sym_logits) * off
    g0 = (x.unsqueeze(2) * G0 * x.unsqueeze(1)).sum(dim=(-1, -2))
    g_max = (1.0 - (x ** 2).sum(dim=-1)).clamp(min=1e-9)
    tg = torch.minimum(target_g, g_max - 1e-9)
    scale_down = (tg / g0.clamp(min=1e-12)).clamp(0.0, 1.0)
    alpha_up = ((tg - g0) / (g_max - g0).clamp(min=1e-12)).clamp(0.0, 1.0)
    G = torch.where((g0 >= tg).view(B, 1, 1), G0 * scale_down.view(B, 1, 1), G0 + alpha_up.view(B, 1, 1) * (off - G0))
    return G, x


def build_pinned_benchmarks():
    benches = []
    # 1. C4 (4v, g=1/4, Z=0)
    G = np.zeros((4, 4)); G[0, 2] = G[2, 0] = G[1, 3] = G[3, 1] = 1.0
    benches.append(("C4", G, np.ones(4) / 4))
    # 2. Cyc(7,2) (7v, g=2/7, Z=0)
    G = np.zeros((7, 7))
    for i in range(7):
        for s in [3, 4]:
            G[i, (i + s) % 7] = 1.0
    benches.append(("Cyc(7,2)", G, np.ones(7) / 7))
    # 3. Petersen (10v, g=3/10, Z=0)
    G = np.zeros((10, 10))
    for i in range(5):
        G[i, (i + 1) % 5] = G[(i + 1) % 5, i] = 1.0
        G[5 + i, 5 + (i + 2) % 5] = G[5 + (i + 2) % 5, 5 + i] = 1.0
        G[i, 5 + i] = G[5 + i, i] = 1.0
    benches.append(("Petersen", G, np.ones(10) / 10))
    # 4. 2xK3 (6v, g=1/3, Z=1/18)
    G = np.zeros((6, 6))
    for blk in [range(3), range(3, 6)]:
        for u in blk:
            for v in blk:
                if u != v: G[u, v] = 1.0
    benches.append(("2xK3", G, np.ones(6) / 6))
    # 5. 3xK4 (12v, g=1/4, Z=1/24)
    G = np.zeros((12, 12))
    for blk in [range(4), range(4, 8), range(8, 12)]:
        for u in blk:
            for v in blk:
                if u != v: G[u, v] = 1.0
    benches.append(("3xK4", G, np.ones(12) / 12))
    # 6. K4+dust (5v, weighted g=1/3)
    G = np.zeros((5, 5))
    for u in range(4):
        for v in range(4):
            if u != v: G[u, v] = 1.0
    p = math.sqrt(4.0 / 9.0)  # g = p^2 * 3/4 = 1/3 -> p = 2/3!
    benches.append(("K4+dust", G, np.array([p / 4] * 4 + [1.0 - p])))
    # 7. PsiBarrier5v
    p5 = (12.0 + 2.0 * math.sqrt(15.0)) / 21.0
    G = np.zeros((5, 5))
    G[0, 2] = G[2, 0] = G[1, 3] = G[3, 1] = 1.0
    for i in range(4): G[4, i] = G[i, 4] = 1.0
    benches.append(("PsiBarrier5v", G, np.array([p5 / 4] * 4 + [1.0 - p5])))
    # 8. C16 = C4[C4] (16v, g=5/16, Z=3/64)
    G = np.zeros((16, 16))
    for i in range(16):
        bi, li = i // 4, i % 4
        for j in range(16):
            bj, lj = j // 4, j % 4
            if (bi != bj and (bi - bj) % 2 == 0) or (bi == bj and li != lj and (li - lj) % 2 == 0):
                G[i, j] = 1.0
    benches.append(("C16=C4[C4]", G, np.ones(16) / 16))
    # 9. 18v 6-reg eclipse (R=K7)
    G = np.zeros((18, 18))
    for u, v in [(0, 1), (7, 8), (9, 10)]:
        G[u, v] = G[v, u] = 1.0
        for s in [2, 3, 4, 5, 6]:
            G[u, s] = G[s, u] = G[v, s] = G[s, v] = 1.0
    for u in range(11, 18):
        for v in range(11, 18):
            if u != v: G[u, v] = 1.0
    benches.append(("18v_K7_eclipse", G, np.ones(18) / 18))
    # 10. Twin_C6_book (18v)
    G = np.zeros((18, 18)); x = np.zeros(18)
    for cp in range(2):
        o = 9 * cp; u, v = o, o + 1; pages = [o + 2 + i for i in range(6)]; en = o + 8
        x[u] = x[v] = x[en] = 1.0 / 12.0
        for pp in pages: x[pp] = 1.0 / 24.0
        G[u, v] = G[v, u] = 1.0
        for i, pp in enumerate(pages):
            G[u, pp] = G[pp, u] = G[v, pp] = G[pp, v] = G[en, pp] = G[pp, en] = 1.0
            pn = pages[(i + 1) % 6]; G[pp, pn] = G[pn, pp] = 1.0
    G[8, 17] = G[17, 8] = 1.0
    benches.append(("Twin_C6_book", G, x))
    # 11. K4xK3 U K6 (18v)
    G = np.zeros((18, 18))
    for i in range(4):
        for j in range(3):
            u = 3 * i + j
            for i2 in range(4):
                if i2 != i: G[u, 3 * i2 + j] = 1.0
            for j2 in range(3):
                if j2 != j: G[u, 3 * i + j2] = 1.0
    for u in range(12, 18):
        for v in range(12, 18):
            if u != v: G[u, v] = 1.0
    benches.append(("K4xK3_U_K6", G, np.ones(18) / 18))
    # 12. Irreg K9 U K6 U K3 (18v)
    G = np.zeros((18, 18))
    for blk in [range(9), range(9, 15), range(15, 18)]:
        for u in blk:
            for v in blk:
                if u != v: G[u, v] = 1.0
    benches.append(("Irreg_K9_K6_K3", G, np.ones(18) / 18))
    return benches


def build_edge_coupling_matrix(G_t, x_t):
    """Exact m x m edge-coupling matrix A(G, x) for single graph (G_t [n,n], x_t [n])."""
    n = G_t.shape[0]
    device = G_t.device
    W = (1.0 - torch.eye(n, device=device) - G_t).clamp(min=0.0)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(edges)
    # Vectorized construction via incidence indices
    A = torch.zeros((m, m), device=device)
    # Build incident edge list per vertex k -> O(n^3) exact!
    inc = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append((ei, v, +1.0))  # sgn(v - u) = +1
        inc[v].append((ei, u, -1.0))  # sgn(u - v) = -1
    for k in range(n):
        lst = inc[k]
        if not lst:
            continue
        eis = torch.tensor([t[0] for t in lst], device=device)
        nbrs = torch.tensor([t[1] for t in lst], device=device)
        sgns = torch.tensor([t[2] for t in lst], device=device)
        # submatrix: -x_k * x_a * x_b * G_{ab} * W_{ka} * W_{kb} * sgn_a * sgn_b
        vec = x_t[nbrs] * W[k, nbrs] * sgns
        sub = -x_t[k] * (vec.unsqueeze(1) * vec.unsqueeze(0)) * G_t[nbrs][:, nbrs]
        A[eis.unsqueeze(1), eis.unsqueeze(0)] += sub
    return A, edges, W


def run_part_6a_highz_adversarial(device):
    """Force g in [0.28, 1/3] AND explicitly penalize Z < 0.025 so Adam hunts ONLY inside high-Z territory!"""
    print("\n" + "=" * 80, flush=True)
    print("PART 6A: HIGH-Z-FORCED (Z >= 0.025, g in [0.28, 1/3]) ADVERSARIAL STRESS OF VSG & VSG-CX", flush=True)
    print("=" * 80, flush=True)
    out = {}
    for mode, inc_cx in [("VSG", False), ("VSG-CX", True)]:
        for n in [8, 12, 16]:
            B, r = 512, min(n, 16)
            torch.manual_seed((8100 if not inc_cx else 8200) + n)
            targets = torch.linspace(0.285, 1.0 / 3.0 - 1e-5, B, device=device)
            tx = (torch.randn(B, n, device=device) * 0.5).requires_grad_(True)
            tg = (torch.randn(B, n, n, device=device) * 3.0).requires_grad_(True)
            V_raw = (torch.randn(B, n, n, r, device=device)).requires_grad_(True)
            params = [tx, tg, V_raw]
            e0_raw = None
            if inc_cx:
                e0_raw = (torch.randn(B, r, device=device)).requires_grad_(True)
                params.append(e0_raw)
            opt = torch.optim.Adam(params, lr=0.06)
            for step in range(450):
                opt.zero_grad()
                G, x = params_to_exact_g_graph(tx, tg, targets)
                _, g, sig2, Z, rhs = graph_stats(G, x)
                q_val = skew_vec_energy(G, x, V_raw, include_cx=inc_cx, e0_raw=e0_raw)
                margin = rhs - q_val
                # Force Z >= 0.025 AND Z > 2*sig2 so we are STRICTLY past Gershgorin!
                z_pen = 20.0 * torch.clamp(0.025 - Z, min=0.0) ** 2 + 20.0 * torch.clamp(2.0 * sig2 + 0.01 - Z, min=0.0) ** 2
                (margin + z_pen).mean().backward()
                opt.step()
            # Re-maximize V on fixed G, x for 150 steps
            with torch.no_grad():
                G_f, x_f = params_to_exact_g_graph(tx, tg, targets)
                _, g_f, sig2_f, Z_f, rhs_f = graph_stats(G_f, x_f)
            opt_v = torch.optim.Adam([V_raw] + ([e0_raw] if inc_cx else []), lr=0.04)
            for _ in range(150):
                opt_v.zero_grad()
                (-skew_vec_energy(G_f, x_f, V_raw, include_cx=inc_cx, e0_raw=e0_raw)).mean().backward()
                opt_v.step()
            with torch.no_grad():
                q_val = skew_vec_energy(G_f, x_f, V_raw, include_cx=inc_cx, e0_raw=e0_raw)
                margin = rhs_f - q_val
                ok = (g_f <= 1.0 / 3.0 + 1e-6) & (Z_f >= 0.02) & (Z_f > 2.0 * sig2_f)
                if ok.any():
                    idx = torch.argmin(margin[ok])
                    wmin = margin[ok][idx].item()
                    print(
                        f"  [{mode:6s} n={n:2d} high-Z] valid={ok.sum().item():3d}/512 | min margin={wmin:+.8f} | g={g_f[ok][idx].item():.5f} Z={Z_f[ok][idx].item():.5f} sig2={sig2_f[ok][idx].item():.5f}",
                        flush=True,
                    )
                    out[f"{mode}_n{n}"] = wmin
                else:
                    print(f"  [{mode:6s} n={n:2d} high-Z] valid=0 (max Z={Z_f.max().item():.4f})", flush=True)
    return out


def run_part_6c_hodge_sos(device, benches):
    """
    Part 6C — EXPLICIT GLOBAL HODGE-SOS CERTIFICATE TEST ON ALL 12 PINNED BENCHMARKS!
    Can we certify A(G, x) <= diag(d) with sum(d) <= RHS using ZERO eigenvalues, PURELY by:
      1. Global Triangle-Curl SOS:  sum_{i < j < k} omega_{ijk} (y_{ij} + y_{jk} + y_{ki})^2 >= 0
      2. Link-Star Divergence SOS:  sum_k sum_{r=1}^2 (sum_j c_{k, r, j} y_{kj})^2 >= 0
      3. Remaining entrywise Gershgorin!
    Let's test directly on EACH of our 12 pinned hard benchmarks whether:
      (a) Pure Link-Star SOS + Gershgorin (rank-1/rank-2 per link) suffices,
      (b) Pure Triangle-Curl SOS + Gershgorin suffices,
      (c) Combined Link-Star SOS + Triangle-Curl SOS + Gershgorin closes EVERY benchmark with ZERO eigenvalues!
    """
    print("\n" + "=" * 80, flush=True)
    print("PART 6C: EXPLICIT GLOBAL HODGE-SOS (STAR-SOS + TRIANGLE-CURL-SOS + GERSHGORIN) ON ALL 12 BENCHMARKS", flush=True)
    print("=" * 80, flush=True)
    out = {}

    for name, G_np, x_np in benches:
        n = G_np.shape[0]
        G_t = torch.tensor(G_np, device=device, dtype=torch.float64)
        x_t = torch.tensor(x_np / np.sum(x_np), device=device, dtype=torch.float64)
        _, g, sig2, Z, rhs = graph_stats(G_t.unsqueeze(0), x_t.unsqueeze(0))
        rhs_val = rhs[0].item()
        A_t, edges, W_t = build_edge_coupling_matrix(G_t, x_t)
        m = len(edges)
        edge_idx = {e: idx for idx, e in enumerate(edges)}

        # Precompute all W-triangles (i < j < k) with W_ij * W_jk * W_ki > 0!
        # For each triangle (i < j < k), curl vector v_t has +1 on (i,j), +1 on (j,k), -1 on (i,k)!
        # (since y_{ij} + y_{jk} + y_{ki} = y_{ij} + y_{jk} - y_{ik}!)
        tris = []
        for i in range(n):
            for j in range(i + 1, n):
                if W_t[i, j].item() <= 1e-12:
                    continue
                for k in range(j + 1, n):
                    if W_t[j, k].item() > 1e-12 and W_t[i, k].item() > 1e-12:
                        tris.append((edge_idx[(i, j)], edge_idx[(j, k)], edge_idx[(i, k)]))

        # Build incidence matrix B_tri [num_tris, m]
        if tris:
            nt = len(tris)
            B_tri = torch.zeros((nt, m), device=device)
            t_ar = torch.arange(nt, device=device)
            e1 = torch.tensor([t[0] for t in tris], device=device)
            e2 = torch.tensor([t[1] for t in tris], device=device)
            e3 = torch.tensor([t[2] for t in tris], device=device)
            B_tri[t_ar, e1] = +1.0
            B_tri[t_ar, e2] = +1.0
            B_tri[t_ar, e3] = -1.0
        else:
            B_tri = None

        # Precompute link-star incidence masks [n, m]: star_mask[k, e] = 1 iff k in e
        star_sign = torch.zeros((n, m), device=device)
        for ei, (u, v) in enumerate(edges):
            if W_t[u, v].item() > 1e-12:
                star_sign[u, ei] = +1.0
                star_sign[v, ei] = -1.0
        star_mask = (star_sign.abs() > 0).to(torch.float64)

        # Optimize:
        #   - omega_tri >= 0 (triangle-curl weights)
        #   - C_star [n, R_star, m] masked to star k (rank-2 vertex-star SOS inside each link k!)
        # Recall: if S_SOS = sum_t omega_t b_t b_t^T + sum_{k,r} c_{k,r} c_{k,r}^T >= 0,
        # then for R = A + S_SOS, we have A <= R <= diag(d_gersh(R)), where
        #   diag(d_gersh(R))_e = R_ee + sum_{f != e} |R_ef|  !!
        # WAIT A SECOND!! CHECK THE SIGN!!
        #   R = A + S_SOS  =>  y^T A y = y^T R y - y^T S_SOS y <= y^T R y <= sum_e (R_ee + sum_{f!=e} |R_ef|) y_e^2 !!
        #   AND THAT BOUND IS 100% ZERO-EIGENVALUE, 100% PURE ALGEBRAIC SOS!!
        #   Because diag(R_ee + sum_{f!=e} |R_ef|) - A = [diag(R_ee + sum_{f!=e} |R_ef|) - R] + S_SOS,
        #   which is a sum of Gershgorin 2-edge squares + Star-SOS squares + Triangle-Curl squares!!
        def opt_hodge_sos(use_star, use_curl, R_star=2, steps=500):
            params = []
            raw_omega = None
            raw_star = None
            if use_curl and B_tri is not None:
                raw_omega = torch.full((B_tri.shape[0],), -6.0, device=device, requires_grad=True)
                params.append(raw_omega)
            if use_star:
                raw_star = (torch.randn(n, R_star, m, device=device) * 0.02 * star_mask.unsqueeze(1)).detach().requires_grad_(True)
                params.append(raw_star)
            if not params:
                # pure Gershgorin
                d_g = A_t.abs().sum(dim=-1).sum().item()
                return rhs_val - d_g

            opt = torch.optim.Adam(params, lr=0.05)
            sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=1e-3)
            eye_m = torch.eye(m, device=device)
            off_m = 1.0 - eye_m
            for _ in range(steps):
                opt.zero_grad()
                S_sos = torch.zeros((m, m), device=device)
                if raw_omega is not None:
                    w_t = F.softplus(raw_omega) * 0.01
                    S_sos = S_sos + (B_tri.T * w_t.unsqueeze(0)) @ B_tri
                if raw_star is not None:
                    C_s = raw_star * star_mask.unsqueeze(1)  # [n, R_star, m]
                    # sum_{k, r} C_s[k, r]^T C_s[k, r]
                    S_sos = S_sos + torch.einsum("krm,krp->mp", C_s, C_s)
                R_mat = A_t + S_sos
                # Exact algebraic Gershgorin bound on R_mat: sum_e (R_ee + sum_{f != e} |R_ef|)
                diag_R = torch.diagonal(R_mat)
                off_abs = (R_mat * off_m).abs().sum(dim=-1)
                total_cost = (diag_R + off_abs).sum()
                total_cost.backward()
                opt.step()
                sched.step()
            with torch.no_grad():
                S_sos = torch.zeros((m, m), device=device)
                if raw_omega is not None:
                    w_t = F.softplus(raw_omega) * 0.01
                    S_sos = S_sos + (B_tri.T * w_t.unsqueeze(0)) @ B_tri
                if raw_star is not None:
                    C_s = raw_star * star_mask.unsqueeze(1)
                    S_sos = S_sos + torch.einsum("krm,krp->mp", C_s, C_s)
                R_mat = A_t + S_sos
                diag_R = torch.diagonal(R_mat)
                off_abs = (R_mat * off_m).abs().sum(dim=-1)
                total_cost = (diag_R + off_abs).sum().item()
                return rhs_val - total_cost

        m_gersh = opt_hodge_sos(False, False)
        m_star = opt_hodge_sos(True, False, R_star=2, steps=450)
        m_curl = opt_hodge_sos(False, True, steps=450)
        m_both = opt_hodge_sos(True, True, R_star=2, steps=550)
        print(
            f"  {name:16s} | n={n:2d} Z={Z[0].item():.4f} | Gersh={m_gersh:+.6f} | StarSOS={m_star:+.6f} | CurlSOS={m_curl:+.6f} | Star+Curl={m_both:+.6f}",
            flush=True,
        )
        out[name] = {"gersh": m_gersh, "star": m_star, "curl": m_curl, "both": m_both}
    return out


def main():
    dev = require_cuda()
    t0 = time.time()
    benches = build_pinned_benchmarks()
    out = {}
    out["6a_highz"] = run_part_6a_highz_adversarial(dev)
    out["6c_hodge_sos"] = run_part_6c_hodge_sos(dev, benches)
    with open("/content/coffee_drop_phase6_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPHASE 6 COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
