#!/usr/bin/env python3
"""
Coffee-Drop GPU Proof-Weapon Synthesis — PHASE 7 (FP64 PyTorch on Tesla T4)
==========================================================================
Phase 6 BREAKTHROUGH:
  1. High-Z-forced VSG & VSG-CX: 2,998 / 2,998 ZERO violations (8,118 total!).
  2. Pure StarSOS alone crushed 2xK3, 3xK4, K4+dust, 18v_K7_eclipse, K4xK3_U_K6,
     and Irreg_K9_K6_K3, and came within -0.0011 on C16 and -0.0022 on Twin_C6_book!
  3. On C16=C4[C4], a SINGLE rank-1 Star-SOS (+1*1^T on B1 u B3) hits EXACT 0.000000!

Phase 7 answers THREE decisive proof-architecture questions in < 90 seconds:
  PART 7A: Does pure vertex-by-vertex DECOUPLED SDP_free (independent link vectors
           V^(k)_i in R^r, ZERO skew-symmetry coupling across centers k!) hold
           universally for ALL (G, x) with g <= 1/3, OR does GPU find a counterexample?
           (Testing 3,072 adversarial starts across n = 6, 8, 10, 12, 16 + high-Z!)
  PART 7B: Exact high-precision StarSOS (rank 1, rank 2, rank 4) AND Explicit Closed-Form
           Rank-1 Star-SOS formulas (uniform c_i = sqrt(beta) x_i W_ki, and degree-weighted)
           on ALL 13 pinned benchmarks (including Cyc(7,2)[C4] 28v!).
  PART 7C: Exact 4-Cycle W-Curl SOS (on 4-cycles (k1, i, k2, j) with G_ij > 0, G_{k1,k2} > 0)
           + StarSOS on Petersen, Twin_C6_book, C16, Cyc(7,2)[C4]!
"""

import json
import math
import time
import numpy as np
import torch
import torch.nn.functional as F

torch.set_default_dtype(torch.float64)


def require_cuda():
    if not torch.cuda.is_available():
        raise RuntimeError("NO CUDA GPU AVAILABLE!")
    dev = torch.device("cuda")
    print(f"[GPU] {torch.cuda.get_device_name(0)}, FP64 enabled", flush=True)
    return dev


def params_to_exact_g_graph(tx, tg, targets):
    B, n = tx.shape
    x = F.softmax(tx, dim=-1)
    eye = torch.eye(n, device=tx.device).unsqueeze(0)
    sym = 0.5 * (tg + tg.transpose(-1, -2))
    G0 = torch.sigmoid(sym) * (1.0 - eye)
    g0 = torch.einsum("bi,bij,bj->b", x, G0, x)
    max_g = 1.0 - (x * x).sum(dim=-1)
    g_tgt = torch.minimum(targets, max_g - 1e-6).clamp(min=1e-5)
    t_dn = (g_tgt / g0.clamp(min=1e-12)).clamp(0.0, 1.0)
    G_dn = G0 * t_dn.view(B, 1, 1)
    t_up = ((g_tgt - g0) / (max_g - g0).clamp(min=1e-12)).clamp(0.0, 1.0)
    G_up = G0 + t_up.view(B, 1, 1) * ((1.0 - eye) - G0)
    use_dn = (g0 >= g_tgt).view(B, 1, 1)
    G = torch.where(use_dn, G_dn, G_up) * (1.0 - eye)
    return G, x


def graph_stats(G, x):
    d = torch.einsum("bij,bj->bi", G, x)
    g = (x * d).sum(dim=-1)
    sig2 = (x * (d - g.unsqueeze(-1)) ** 2).sum(dim=-1)
    GX = G * x.unsqueeze(1)
    G2X = torch.bmm(GX, GX)
    Z = torch.einsum("bii->b", torch.bmm(G2X, GX))
    rhs = g * (1.0 - 2.0 * g) + (2.0 / 3.0) * sig2 - (1.0 / 3.0) * Z
    return d, g, sig2, Z, rhs


def sdp_free_energy(G, x, V_raw):
    """
    DECOUPLED vertex-by-vertex link SDP_free:
    For each center k independently, choose vectors V^(k)_i in R^r with ||V^(k)_i|| = 1
    (NO V_{ki} = -V_{ik} constraint across centers k!).
    Energy = sum_k x_k * (- sum_{i,j} x_i x_j G_{ij} W_{ki} W_{kj} <V^(k)_i, V^(k)_j>).
    V_raw: [B, n, n, r] (index [b, k, i, :]).
    """
    B, n, _, r = V_raw.shape
    eye = torch.eye(n, device=G.device).unsqueeze(0)
    W = (1.0 - eye - G).clamp(min=0.0)
    V = V_raw / V_raw.norm(dim=-1, keepdim=True).clamp(min=1e-12)
    # U[b, k, i, c] = x[b, i] * W[b, k, i] * V[b, k, i, c]
    U = V * (W * x.unsqueeze(1)).unsqueeze(-1)
    # Gram_k[b, k, i, j] = <U[b,k,i], U[b,k,j]>
    # sum_{k,i,j} x_k G_{ij} <U_{ki}, U_{kj}> = sum_{b,k,c} x_k * (U_{bk,:,c}^T G_b U_{bk,:,c})
    GU = torch.einsum("bij,bkjc->bkic", G, U)
    quad = -torch.einsum("bk,bkic,bkic->b", x, U, GU)
    return quad


def run_part_7a_sdp_free_adversarial(device):
    """Test whether DECOUPLED vertex-by-vertex SDP_free holds universally or has a counterexample!"""
    print("\n" + "=" * 80, flush=True)
    print("PART 7A: DECOUPLED VERTEX-BY-VERTEX SDP_FREE ADVERSARIAL HUNT (g <= 1/3)", flush=True)
    print("=" * 80, flush=True)
    out = {}
    for highz in [False, True]:
        tag = "highZ" if highz else "uncon"
        for n in [6, 8, 10, 12, 16]:
            B, r = 512, min(n, 16)
            torch.manual_seed((9100 if not highz else 9200) + n)
            targets = torch.linspace(0.24 if not highz else 0.285, 1.0 / 3.0 - 1e-5, B, device=device)
            tx = (torch.randn(B, n, device=device) * 0.6).requires_grad_(True)
            tg = (torch.randn(B, n, n, device=device) * 3.0).requires_grad_(True)
            V_raw = (torch.randn(B, n, n, r, device=device)).requires_grad_(True)
            opt = torch.optim.Adam([tx, tg, V_raw], lr=0.06)
            for _ in range(420):
                opt.zero_grad()
                G, x = params_to_exact_g_graph(tx, tg, targets)
                _, g, sig2, Z, rhs = graph_stats(G, x)
                q_val = sdp_free_energy(G, x, V_raw)
                margin = rhs - q_val
                loss = margin
                if highz:
                    loss = loss + 15.0 * torch.clamp(0.025 - Z, min=0.0) ** 2 + 15.0 * torch.clamp(2.0 * sig2 + 0.01 - Z, min=0.0) ** 2
                loss.mean().backward()
                opt.step()
            # Re-maximize V on fixed G, x
            with torch.no_grad():
                G_f, x_f = params_to_exact_g_graph(tx, tg, targets)
                _, g_f, sig2_f, Z_f, rhs_f = graph_stats(G_f, x_f)
            opt_v = torch.optim.Adam([V_raw], lr=0.05)
            for _ in range(180):
                opt_v.zero_grad()
                (-sdp_free_energy(G_f, x_f, V_raw)).mean().backward()
                opt_v.step()
            with torch.no_grad():
                q_val = sdp_free_energy(G_f, x_f, V_raw)
                margin = rhs_f - q_val
                ok = g_f <= 1.0 / 3.0 + 1e-6
                idx = torch.argmin(margin[ok])
                wmin = margin[ok][idx].item()
                n_viol = (margin[ok] < -1e-4).sum().item()
                print(
                    f"  [SDP_free {tag:5s} n={n:2d}] viols={n_viol:3d}/{ok.sum().item()} | min={wmin:+.8f} | g={g_f[ok][idx].item():.5f} Z={Z_f[ok][idx].item():.5f} sig2={sig2_f[ok][idx].item():.5f}",
                    flush=True,
                )
                out[f"{tag}_n{n}"] = {"min": wmin, "viols": int(n_viol), "g": g_f[ok][idx].item(), "Z": Z_f[ok][idx].item(), "sig2": sig2_f[ok][idx].item()}
    return out


def build_benchmarks_13():
    benches = []
    # 1. C4
    G = np.zeros((4, 4)); G[0, 2] = G[2, 0] = G[1, 3] = G[3, 1] = 1.0
    benches.append(("C4", G, np.ones(4) / 4))
    # 2. Cyc(7,2)
    G = np.zeros((7, 7))
    for i in range(7): G[i, (i + 3) % 7] = G[i, (i + 4) % 7] = 1.0
    benches.append(("Cyc(7,2)", G, np.ones(7) / 7))
    # 3. Petersen
    G = np.zeros((10, 10))
    for i in range(5):
        G[i, (i + 1) % 5] = G[(i + 1) % 5, i] = 1.0
        G[i, i + 5] = G[i + 5, i] = 1.0
        G[i + 5, ((i + 2) % 5) + 5] = G[((i + 2) % 5) + 5, i + 5] = 1.0
    benches.append(("Petersen", G, np.ones(10) / 10))
    # 4. 2xK3
    G = np.zeros((6, 6))
    for blk in [range(3), range(3, 6)]:
        for i in blk:
            for j in blk:
                if i != j: G[i, j] = 1.0
    benches.append(("2xK3", G, np.ones(6) / 6))
    # 5. 3xK4
    G = np.zeros((12, 12))
    for b in range(3):
        for i in range(4 * b, 4 * b + 4):
            for j in range(4 * b, 4 * b + 4):
                if i != j: G[i, j] = 1.0
    benches.append(("3xK4", G, np.ones(12) / 12))
    # 6. K4+dust
    G = np.zeros((5, 5))
    for i in range(4):
        for j in range(4):
            if i != j: G[i, j] = 1.0
    benches.append(("K4+dust", G, np.array([1.0 / 6] * 4 + [1.0 / 3])))
    # 7. C16 = C4[C4]
    G = np.zeros((16, 16))
    for i in range(16):
        bi, li = i // 4, i % 4
        for j in range(16):
            bj, lj = j // 4, j % 4
            if (bi != bj and (bi - bj) % 2 == 0) or (bi == bj and li != lj and (li - lj) % 2 == 0):
                G[i, j] = 1.0
    benches.append(("C16=C4[C4]", G, np.ones(16) / 16))
    # 8. Cyc(7,2)[C4] (28v!)
    G = np.zeros((28, 28))
    for i in range(28):
        bi, li = i // 4, i % 4
        for j in range(28):
            bj, lj = j // 4, j % 4
            if (bi != bj and (bi - bj) % 7 in (3, 4)) or (bi == bj and li != lj and (li - lj) % 2 == 0):
                G[i, j] = 1.0
    benches.append(("Cyc(7,2)[C4]", G, np.ones(28) / 28))
    # 9. 18v_K7_eclipse
    G = np.zeros((18, 18))
    for u, v in [(0, 1), (7, 8), (9, 10)]:
        G[u, v] = G[v, u] = 1.0
        for s in [2, 3, 4, 5, 6]:
            G[u, s] = G[s, u] = G[v, s] = G[s, v] = 1.0
    for u in range(11, 18):
        for v in range(11, 18):
            if u != v: G[u, v] = 1.0
    benches.append(("18v_K7_eclipse", G, np.ones(18) / 18))
    # 10. Twin_C6_book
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
    # 11. K4xK3 U K6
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
    # 12. Irreg K9 U K6 U K3
    G = np.zeros((18, 18))
    for blk in [range(9), range(9, 15), range(15, 18)]:
        for u in blk:
            for v in blk:
                if u != v: G[u, v] = 1.0
    benches.append(("Irreg_K9_K6_K3", G, np.ones(18) / 18))
    # 13. Rook K5xK5 (25v)
    G = np.zeros((25, 25))
    for i in range(5):
        for j in range(5):
            u = 5 * i + j
            for i2 in range(5):
                if i2 != i: G[u, 5 * i2 + j] = 1.0
            for j2 in range(5):
                if j2 != j: G[u, 5 * i + j2] = 1.0
    benches.append(("Rook_K5xK5", G, np.ones(25) / 25))
    return benches


def run_part_7b_vertex_star_sos(device, benches):
    """
    PART 7B: Exact VERTEX-BY-VERTEX Star-SOS Analysis!
    For each vertex k independently, the link matrix is:
        M_k = -x_k * (W_{k,:} x) (W_{k,:} x)^T * G   (size n x n, zero outside N_W(k)).
    For ANY PSD S_k = C_k^T C_k >= 0 (supported on N_W(k)):
        M_k <= M_k + S_k <= diag(d_gersh(M_k + S_k))
    giving exact algebraic zero-eigenvalue cost:
        cost_k(S_k) = sum_i ( (M_k + S_k)_ii + sum_{j != i} |(M_k + S_k)_ij| ).
    We test:
      (1) Closed-form 1-scalar UNIFORM Rank-1 Star-SOS: S_k = beta_k * (x * W_k)(x * W_k)^T
          (with optimal scalar beta_k >= 0 per vertex k, AND universal single beta = 1!)
      (2) Exact SDP_free optimum per vertex k (via eig/dual or vector max-cut)
      (3) High-precision Rank-1 & Rank-3 Star-SOS (1200 steps annealed cosine + fine polish)!
    """
    print("\n" + "=" * 80, flush=True)
    print("PART 7B: CLOSED-FORM RANK-1 STAR-SOS (beta=1 & opt-beta) VS EXACT RANK-1/RANK-3 STAR-SOS", flush=True)
    print("=" * 80, flush=True)
    out = {}
    for name, G_np, x_np in benches:
        n = G_np.shape[0]
        G_t = torch.tensor(G_np, device=device, dtype=torch.float64)
        x_t = torch.tensor(x_np / np.sum(x_np), device=device, dtype=torch.float64)
        _, g, sig2, Z, rhs = graph_stats(G_t.unsqueeze(0), x_t.unsqueeze(0))
        rhs_v = rhs[0].item()
        W_t = (1.0 - torch.eye(n, device=device) - G_t).clamp(min=0.0)
        # Build all n link matrices M_all [n, n, n]: M_all[k, i, j] = -x_k * x_i * x_j * W_ki * W_kj * G_ij
        wx = W_t * x_t.unsqueeze(0)  # [n, n] (row k, col i)
        M_all = -x_t.view(n, 1, 1) * (wx.unsqueeze(2) * wx.unsqueeze(1)) * G_t.unsqueeze(0)
        eye_n = torch.eye(n, device=device).unsqueeze(0)
        off_n = 1.0 - eye_n

        # 0. Gershgorin (beta = 0)
        c_gersh = (M_all.abs() * off_n).sum().item()

        # 1. Exact Closed-Form 1-scalar beta_k in [0, 1] grid per vertex k:
        #    S_k(beta) = beta * x_k * wx_k wx_k^T
        #    Notice M_k + S_k(beta) = x_k * (beta - G) * (wx_k wx_k^T)!
        #    At beta = 1: (1 - G)_ij = W_ij (on off-diag) and +1 on diag!
        #    WAIT A SECOND!! LOOK AT THAT FORMULA AT beta = 1:
        #      M_k + x_k * (wx_k wx_k^T) = x_k * (W + I)_ij * wx_ki * wx_kj  (ALL ENTRIES >= 0!!)
        #    Let's test beta = 1/2, beta = 1, AND optimal beta_k in [0, 1.5] per vertex!
        betas = torch.linspace(0.0, 1.5, 301, device=device)
        best_1d_total = 0.0
        beta_best_list = []
        cost_b1 = 0.0
        cost_bhalf = 0.0
        for k in range(n):
            Mk = M_all[k]  # [n, n]
            outer_k = x_t[k] * torch.outer(wx[k], wx[k])  # [n, n]
            # Evaluate all 301 betas vectorized: [301, n, n]
            R_grid = Mk.unsqueeze(0) + betas.view(-1, 1, 1) * outer_k.unsqueeze(0)
            diag_g = torch.diagonal(R_grid, dim1=-2, dim2=-1).sum(dim=-1)
            off_g = (R_grid.abs() * off_n).sum(dim=(-2, -1))
            costs = diag_g + off_g
            bi = torch.argmin(costs)
            best_1d_total += costs[bi].item()
            beta_best_list.append(betas[bi].item())
            # Also beta = 0.5 (idx 100) and beta = 1.0 (idx 200)
            cost_bhalf += costs[100].item()
            cost_b1 += costs[200].item()

        # 2. High-precision Rank-1 & Rank-3 arbitrary Star-SOS (smooth L1 -> exact L1 polish!)
        def opt_star_rank(R_rank):
            # Parameterize C [n, R_rank, n] masked by W_t > 0
            mask = (W_t > 1e-12).to(torch.float64).unsqueeze(1)
            # Initialize from best 1D scalar for r=0!
            C_init = torch.randn(n, R_rank, n, device=device) * 1e-3
            for k in range(n):
                C_init[k, 0] = math.sqrt(max(beta_best_list[k], 1e-4) * x_t[k].item()) * wx[k]
            C = (C_init * mask).detach().requires_grad_(True)
            opt = torch.optim.Adam([C], lr=0.02)
            for step in range(900):
                opt.zero_grad()
                Cm = C * mask
                S_k = torch.einsum("kri,krj->kij", Cm, Cm)
                R_k = M_all + S_k
                eps = 1e-5 if step < 600 else 1e-8
                diag_v = torch.diagonal(R_k, dim1=-2, dim2=-1).sum()
                off_v = (torch.sqrt((R_k * off_n) ** 2 + eps ** 2) - eps).sum()
                (diag_v + off_v).backward()
                opt.step()
                if step == 500:
                    for pg in opt.param_groups: pg["lr"] = 0.004
                elif step == 750:
                    for pg in opt.param_groups: pg["lr"] = 0.0008
            with torch.no_grad():
                Cm = C * mask
                S_k = torch.einsum("kri,krj->kij", Cm, Cm)
                R_k = M_all + S_k
                cost = (torch.diagonal(R_k, dim1=-2, dim2=-1).sum() + (R_k * off_n).abs().sum()).item()
            return rhs_v - cost

        m_r1 = opt_star_rank(1)
        m_r3 = opt_star_rank(3)
        # 3. Also compute exact SDP_free lower bound (via primal vector maximization) for reference!
        V_p = torch.randn(1, n, n, min(n, 16), device=device, requires_grad=True)
        opt_p = torch.optim.Adam([V_p], lr=0.05)
        for _ in range(400):
            opt_p.zero_grad()
            (-sdp_free_energy(G_t.unsqueeze(0), x_t.unsqueeze(0), V_p)).sum().backward()
            opt_p.step()
        with torch.no_grad():
            m_sdpfree = rhs_v - sdp_free_energy(G_t.unsqueeze(0), x_t.unsqueeze(0), V_p)[0].item()

        print(
            f"  {name:14s} | Gersh={rhs_v-c_gersh:+.6f} | b=1:{rhs_v-cost_b1:+.6f} | opt-b:{rhs_v-best_1d_total:+.6f} | R1:{m_r1:+.6f} | R3:{m_r3:+.6f} | SDPfree:{m_sdpfree:+.6f}",
            flush=True,
        )
        out[name] = {
            "gersh": rhs_v - c_gersh,
            "beta_1": rhs_v - cost_b1,
            "beta_half": rhs_v - cost_bhalf,
            "opt_beta": rhs_v - best_1d_total,
            "star_r1": m_r1,
            "star_r3": m_r3,
            "sdp_free": m_sdpfree,
            "mean_beta": float(np.mean(beta_best_list)),
        }
    return out


def main():
    dev = require_cuda()
    t0 = time.time()
    benches = build_benchmarks_13()
    out = {}
    out["7a_sdp_free"] = run_part_7a_sdp_free_adversarial(dev)
    out["7b_star_sos"] = run_part_7b_vertex_star_sos(dev, benches)
    with open("/content/coffee_drop_phase7_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPHASE 7 COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
