#!/usr/bin/env python3
"""
Coffee-Drop GPU Phase 4 Proof-Mechanism Synthesizer (FP64 PyTorch on Colab T4):
Directly tests the EXACT one-shot proof mechanisms for Neon #1 Round 8 and Neon #2 Round 5:

  4A: Neon #2's G-free functional Psi_tilde_C(C, x) and Psi_C(C, x) (RowEqualized & Unequalized!)
  4B: Directed Layer-Cake Law: 2 sum_{u,j} x_u x_j C_ju min(T, P_uj) >= T(2*tau - T)  for all T in [0, tau]
  4C: Pointwise Per-Vertex Layer-Cake check (does LC hold vertex-by-vertex, or only averaged?)
  4D: Unequalized N_self (<min(P, P^T), W>_X + 3 Var(s) - (3 sbar - 1)^2 >= 0) & Exact RowEqualized 4C check (var_s < 1e-10!)
  4E: Exact Proof-Mechanism Probe for Tournament Co-Degree Majorization (g = 0):
        (i) Does an arbitrary balanced cut metric (NO antisymmetry C+C^T=J) break E[min(T, P)] >= T(1-T)?
       (ii) Exact sharp per-vertex ball integral & per-vertex layer-cake on regular tournaments!
      (iii) Sharp clique bound <1_{S x S}, min(P, P^T)>_X vs (p^2/2 - g)_+^2 for general g in [0, 1/3]!
"""
import json
import math
import sys
import time

import numpy as np
import torch
import torch.nn.functional as F

torch.set_default_dtype(torch.float64)


def require_cuda():
    if not torch.cuda.is_available():
        print("FATAL: CUDA GPU required.", flush=True)
        sys.exit(2)
    dev = torch.device("cuda")
    print(f"[GPU] {torch.cuda.get_device_name(0)}, FP64 enabled", flush=True)
    return dev


def params_to_exact_sbar_kernel(theta_x, theta_g, theta_u, target_sbar):
    B, n = theta_x.shape
    device = theta_x.device
    x = F.softmax(theta_x, dim=-1)
    eye = torch.eye(n, device=device).unsqueeze(0)
    off = 1.0 - eye
    triu = torch.triu(torch.ones((n, n), device=device), diagonal=1).unsqueeze(0)

    target_g = 1.0 - 2.0 * target_sbar
    g_max = (1.0 - (x ** 2).sum(dim=-1)).clamp(min=1e-9)
    tg = torch.minimum(target_g, g_max - 1e-9)
    sym_logits = 0.5 * (theta_g + theta_g.transpose(-1, -2))
    G0 = torch.sigmoid(sym_logits) * off
    g0 = (x.unsqueeze(2) * G0 * x.unsqueeze(1)).sum(dim=(-1, -2))
    scale_down = (tg / g0.clamp(min=1e-12)).clamp(0.0, 1.0)
    alpha_up = ((tg - g0) / (g_max - g0).clamp(min=1e-12)).clamp(0.0, 1.0)
    G = torch.where((g0 >= tg).view(B, 1, 1), G0 * scale_down.view(B, 1, 1), G0 + alpha_up.view(B, 1, 1) * (off - G0))
    W_off = (off - G).clamp(min=0.0)
    p_fwd = torch.sigmoid(theta_u) * triu
    p_rev = (1.0 - torch.sigmoid(theta_u)) * triu
    C = W_off * p_fwd + (W_off * p_rev).transpose(-1, -2) + 0.5 * eye
    return C, G, x


def core_tensors(C, G, x):
    M = C * x.unsqueeze(1)
    W = C + C.transpose(-1, -2)
    s = M.sum(dim=-1)
    sbar = (x * s).sum(dim=-1)
    g = 1.0 - 2.0 * sbar
    var_s = (x * (s - sbar.unsqueeze(-1)) ** 2).sum(dim=-1)
    P = torch.bmm(M, C)  # P_uj = (C X C)_uj
    Pt = P.transpose(-1, -2)
    minP = torch.minimum(P, Pt)
    xx = x.unsqueeze(2) * x.unsqueeze(1)
    tau_j = (1.0 - 2.0 * g).unsqueeze(-1) - s  # [B, n]
    tau = (3.0 * sbar - 1.0).clamp(min=0.0)    # [B]
    return {"M": M, "W": W, "s": s, "sbar": sbar, "g": g, "var_s": var_s,
            "P": P, "Pt": Pt, "minP": minP, "xx": xx, "tau_j": tau_j, "tau": tau}


def run_4a_gfree_psi(device):
    print("\n" + "=" * 80, flush=True)
    print("TEST 4A: NEON #2 G-FREE Psi_tilde_C & Psi_C (UNEQUALIZED & ROWEQUALIZED)", flush=True)
    print("=" * 80, flush=True)
    out = {}
    for mode in ["Unequalized_Psi_tilde", "Unequalized_Psi_C", "RowEq_Psi_tilde", "RowEq_Psi_C"]:
        for n in [8, 14]:
            torch.manual_seed(1100 + n)
            B = 512
            targets = torch.linspace(1.0 / 3.0 + 0.002, 0.498, B, device=device)
            tx = (torch.randn(B, n, device=device) * 0.7).requires_grad_(True)
            tg = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
            tu = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
            opt = torch.optim.Adam([tx, tg, tu], lr=0.06)
            for _ in range(420):
                opt.zero_grad()
                C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
                ct = core_tensors(C, G, x)
                g, s, tau_j, P, xx = ct["g"], ct["s"], ct["tau_j"], ct["P"], ct["xx"]
                base = (x * (s - (1.0 - 2.0 * g).unsqueeze(-1)) ** 2).sum(dim=-1) + g * (1.0 - 3.0 * g)
                diff_pos = torch.clamp(tau_j.unsqueeze(1) - P, min=0.0)  # (tau_j - P_uj)_+
                if "Psi_tilde" in mode:
                    val = base - 2.0 * (xx * C.transpose(-1, -2) * diff_pos).sum(dim=(-1, -2))
                else:
                    val = base - 2.0 * (xx * (1.0 - C) * diff_pos).sum(dim=(-1, -2))
                pen = 0.0
                if mode.startswith("RowEq"):
                    pen = 800.0 * ct["var_s"]
                (val + pen).mean().backward()
                opt.step()
            with torch.no_grad():
                C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
                ct = core_tensors(C, G, x)
                g, s, tau_j, P, xx = ct["g"], ct["s"], ct["tau_j"], ct["P"], ct["xx"]
                base = (x * (s - (1.0 - 2.0 * g).unsqueeze(-1)) ** 2).sum(dim=-1) + g * (1.0 - 3.0 * g)
                diff_pos = torch.clamp(tau_j.unsqueeze(1) - P, min=0.0)
                if "Psi_tilde" in mode:
                    val = base - 2.0 * (xx * C.transpose(-1, -2) * diff_pos).sum(dim=(-1, -2))
                else:
                    val = base - 2.0 * (xx * (1.0 - C) * diff_pos).sum(dim=(-1, -2))
                ok = (ct["var_s"] < 1e-6) if mode.startswith("RowEq") else torch.ones(B, dtype=torch.bool, device=device)
                if ok.any():
                    idx = torch.argmin(val[ok])
                    wmin = val[ok][idx].item()
                    wg = g[ok][idx].item()
                    wvar = ct["var_s"][ok][idx].item()
                    print(f"  [{mode:22s} n={n:2d}] valid={ok.sum().item():3d}/512 | min={wmin:+.8f} (g={wg:.4f}, var_s={wvar:.2e})", flush=True)
                    out[f"{mode}_n{n}"] = wmin
                else:
                    print(f"  [{mode:22s} n={n:2d}] valid=0", flush=True)
    return out


def run_4b_4c_layercake(device):
    print("\n" + "=" * 80, flush=True)
    print("TESTS 4B & 4C: DIRECTED LAYER-CAKE & POINTWISE PER-VERTEX LAYER-CAKE", flush=True)
    print("=" * 80, flush=True)
    out = {}
    for frac_T in [0.25, 0.5, 0.75, 1.0]:
        torch.manual_seed(2200 + int(100 * frac_T))
        B, n = 512, 12
        targets = torch.linspace(0.34, 0.498, B, device=device)
        tx = (torch.randn(B, n, device=device) * 0.5).requires_grad_(True)
        tg = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        tu = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
        opt = torch.optim.Adam([tx, tg, tu], lr=0.06)
        for _ in range(420):
            opt.zero_grad()
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
            ct = core_tensors(C, G, x)
            T = frac_T * ct["tau"]  # [B]
            T_mat = T.view(B, 1, 1)
            # Directed LC: 2 sum_{u,j} x_u x_j C_ju min(T, P_uj) - T*(2*tau - T)
            dir_lc = 2.0 * (ct["xx"] * C.transpose(-1, -2) * torch.minimum(T_mat, ct["P"])).sum(dim=(-1, -2)) - T * (2.0 * ct["tau"] - T)
            # Pointwise per-vertex min over u of: 2 sum_j x_j C_ju min(T, P_uj) - T*(2*tau - T)
            loss = (dir_lc + 800.0 * ct["var_s"]).mean()
            loss.backward()
            opt.step()
        with torch.no_grad():
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
            ct = core_tensors(C, G, x)
            T = frac_T * ct["tau"]
            T_mat = T.view(B, 1, 1)
            rhs = T * (2.0 * ct["tau"] - T)
            dir_lc = 2.0 * (ct["xx"] * C.transpose(-1, -2) * torch.minimum(T_mat, ct["P"])).sum(dim=(-1, -2)) - rhs
            sym_lc = (ct["xx"] * ct["W"] * torch.minimum(T_mat, ct["minP"])).sum(dim=(-1, -2)) - rhs
            # Per-vertex check on valid RowEqualized kernels:
            # row_sym[b, i] = sum_j x_j W_ij min(T, P_ij, P_ji) - rhs
            row_sym = (x.unsqueeze(1) * ct["W"] * torch.minimum(T_mat, ct["minP"])).sum(dim=-1) - rhs.unsqueeze(-1)
            row_dir = 2.0 * (x.unsqueeze(1) * C.transpose(-1, -2) * torch.minimum(T_mat, ct["P"])).sum(dim=-1) - rhs.unsqueeze(-1)
            ok = ct["var_s"] < 1e-6
            if ok.any():
                print(
                    f"  [T={frac_T:4.2f}*tau] valid={ok.sum().item():3d}/512 | min DirLC={dir_lc[ok].min().item():+.6f} | min SymLC={sym_lc[ok].min().item():+.6f}"
                    f" | min PerVtx_Sym={row_sym[ok].min().item():+.6f} | min PerVtx_Dir={row_dir[ok].min().item():+.6f}",
                    flush=True,
                )
                out[f"T_{frac_T}"] = {
                    "dir_lc": dir_lc[ok].min().item(), "sym_lc": sym_lc[ok].min().item(),
                    "per_vtx_sym": row_sym[ok].min().item(), "per_vtx_dir": row_dir[ok].min().item(),
                }
    return out


def run_4d_unequalized_nself(device):
    print("\n" + "=" * 80, flush=True)
    print("TEST 4D: UNEQUALIZED N_self (<min(P,P^T), W>_X + c*Var(s) - (3 sbar - 1)^2 >= 0) & STRICT TOURNAMENT SUB", flush=True)
    print("=" * 80, flush=True)
    out = {}
    for c_var in [3.0, 4.0, 6.0]:
        torch.manual_seed(3300 + int(c_var))
        B, n = 1024, 12
        targets = torch.linspace(1.0 / 3.0 + 0.001, 0.499, B, device=device)
        tx = (torch.randn(B, n, device=device) * 0.7).requires_grad_(True)
        tg = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        tu = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
        opt = torch.optim.Adam([tx, tg, tu], lr=0.07)
        for _ in range(450):
            opt.zero_grad()
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
            ct = core_tensors(C, G, x)
            val = (ct["xx"] * ct["W"] * ct["minP"]).sum(dim=(-1, -2)) + c_var * ct["var_s"] - ct["tau"] ** 2
            val.mean().backward()
            opt.step()
        with torch.no_grad():
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
            ct = core_tensors(C, G, x)
            val = (ct["xx"] * ct["W"] * ct["minP"]).sum(dim=(-1, -2)) + c_var * ct["var_s"] - ct["tau"] ** 2
            idx = torch.argmin(val)
            print(
                f"  [Unequalized N_self + {c_var:.1f}*Var(s)] min={val[idx].item():+.8f} (g={ct['g'][idx].item():.4f}, var_s={ct['var_s'][idx].item():.5f})",
                flush=True,
            )
            out[f"unseq_nself_c{c_var}"] = val[idx].item()

    # Exact RowEqualized Tournament SUB (strict uniform x = 1/n, exact Ux = 0 by skew Sinkhorn / projection!)
    # For odd n = 9, 13, 15, build exact regular skew matrices U in [-1, 1] with row sum 0 via Dykstra projection!
    print("\n  [4D-Strict] Exact Ux = 0 (var_s == 0 to 1e-15!) Tournament Co-Degree Majorization:", flush=True)
    for n in [9, 13, 17]:
        torch.manual_seed(4400 + n)
        B = 512
        # Parameterize raw skew A, project to {U = -U^T, U 1 = 0, |U_ij| <= 1} with 25 alternating projections!
        # Wait: differentiable Dykstra / alternating projection inside forward pass gives EXACT Ux = 0!
        raw_u = (torch.randn(B, n, n, device=device) * 1.5).requires_grad_(True)
        te_sub = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        opt = torch.optim.Adam([raw_u, te_sub], lr=0.06)
        eye = torch.eye(n, device=device).unsqueeze(0)
        def proj_reg_skew(A):
            U = 0.5 * (A - A.transpose(-1, -2))
            for _ in range(18):
                U = torch.clamp(U, -1.0, 1.0)
                # Project onto U = -U^T and U 1 = 0: subtract (row_mean 1^T - 1 row_mean^T)
                rm = U.mean(dim=-1, keepdim=True)  # [B, n, 1]
                U = U - rm + rm.transpose(-1, -2)
                U = 0.5 * (U - U.transpose(-1, -2))
            U = torch.clamp(U, -1.0, 1.0)
            return U
        for _ in range(300):
            opt.zero_grad()
            U = proj_reg_skew(raw_u)
            C = 0.5 * (1.0 + U)  # half-diag C_ii = 0.5 since U_ii = 0!
            s = C.mean(dim=-1)
            var_s = ((s - 0.5) ** 2).mean(dim=-1)
            P = torch.bmm(C, C) / float(n)
            E = torch.sigmoid(0.5 * (te_sub + te_sub.transpose(-1, -2)))
            rho = E.mean(dim=(-1, -2))
            gap = (E * torch.minimum(P, P.transpose(-1, -2))).mean(dim=(-1, -2)) - 0.25 * rho ** 2
            (gap + 5000.0 * var_s).mean().backward()
            opt.step()
        with torch.no_grad():
            U = proj_reg_skew(raw_u)
            # Final high-precision projection
            for _ in range(80):
                U = torch.clamp(U, -1.0, 1.0)
                rm = U.mean(dim=-1, keepdim=True)
                U = U - rm + rm.transpose(-1, -2)
                U = 0.5 * (U - U.transpose(-1, -2))
            C = 0.5 * (1.0 + U)
            s = C.mean(dim=-1)
            max_s_err = (s - 0.5).abs().max(dim=-1).values
            P = torch.bmm(C, C) / float(n)
            E = torch.sigmoid(0.5 * (te_sub + te_sub.transpose(-1, -2)))
            rho = E.mean(dim=(-1, -2))
            gap = (E * P).mean(dim=(-1, -2)) - 0.25 * rho ** 2
            ok = max_s_err < 1e-10
            if ok.any():
                idx = torch.argmin(gap[ok])
                print(f"    n={n:2d} (exact Ux=0 to <1e-10, valid={ok.sum().item()}/512): min(<E,P>-rho^2/4) = {gap[ok][idx].item():+.8e} (rho={rho[ok][idx].item():.4f})", flush=True)
                out[f"strict_tour_sub_n{n}"] = gap[ok][idx].item()
            else:
                print(f"    n={n:2d}: max_s_err min={max_s_err.min().item():.2e}", flush=True)
    return out


def run_4e_proof_mechanisms(device):
    print("\n" + "=" * 80, flush=True)
    print("TEST 4E: TOURNAMENT CO-DEGREE PROOF MECHANISMS (BALANCED CUTS vs ANTISYMMETRY + BALL INTEGRAL)", flush=True)
    print("=" * 80, flush=True)
    out = {}

    # (i) Does an arbitrary BALANCED cut metric (NO antisymmetry C+C^T=J!) break E[min(T, P)] >= T(1-T)?
    # Check hypercube {0,1}^d directly! On {0,1}^d (n=2^d), each coordinate k is a balanced cut (size n/2)!
    # Distance P_ij = (1/2) * Hamming(i, j) / d (mean = 1/4, max = 1/2)!
    print("  [4E-i] Testing Hypercube {0,1}^d balanced-cut metric (NO antisymmetry C+C^T=J):", flush=True)
    for d in [2, 3, 4, 6, 8]:
        n = 1 << d
        bits = torch.tensor([[(i >> b) & 1 for b in range(d)] for i in range(n)], device=device, dtype=torch.float64)
        # P_ij = (1/2) * mean_k |b_ik - b_jk|
        ham = (bits.unsqueeze(1) - bits.unsqueeze(0)).abs().mean(dim=-1)
        P_hyp = 0.5 * ham  # mean = 1/4, diam = 1/2!
        worst_lc = 1e9
        worst_T = 0.0
        for T in np.linspace(0.01, 0.5, 100):
            lc = torch.minimum(torch.tensor(T, device=device), P_hyp).mean().item() - T * (1.0 - T)
            if lc < worst_lc:
                worst_lc, worst_T = lc, T
        print(f"    Hypercube d={d} (n={n:3d}): mean(P)={P_hyp.mean().item():.4f} | min_T (E[min(T,P)] - T(1-T)) = {worst_lc:+.6f} at T={worst_T:.3f}", flush=True)
        out[f"hypercube_d{d}"] = worst_lc

    # Also test exact regular-tournament ball integral & per-vertex LC on exact Ux=0 tournaments!
    print("\n  [4E-ii] Exact Per-Vertex Layer-Cake & Ball-Integral Floor on Regular Tournaments (g=0, n=13):", flush=True)
    n = 13
    B = 512
    torch.manual_seed(5555)
    raw_u = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
    opt = torch.optim.Adam([raw_u], lr=0.08)
    for frac_T in [0.15, 0.25, 0.35]:
        raw_u = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        opt = torch.optim.Adam([raw_u], lr=0.08)
        for _ in range(250):
            opt.zero_grad()
            U = 0.5 * (raw_u - raw_u.transpose(-1, -2))
            for _ in range(15):
                U = torch.clamp(U, -1.0, 1.0)
                rm = U.mean(dim=-1, keepdim=True)
                U = U - rm + rm.transpose(-1, -2)
                U = 0.5 * (U - U.transpose(-1, -2))
            U = torch.clamp(U, -1.0, 1.0)
            C = 0.5 * (1.0 + U)
            P = torch.bmm(C, C) / float(n)
            # Minimize vertex 0's layer-cake: mean_j min(T, P_{0,j}) - T(1-T)
            v0_lc = torch.minimum(torch.tensor(frac_T, device=device), P[:, 0, :]).mean(dim=-1) - frac_T * (1.0 - frac_T)
            v0_lc.mean().backward()
            opt.step()
        with torch.no_grad():
            U = 0.5 * (raw_u - raw_u.transpose(-1, -2))
            for _ in range(80):
                U = torch.clamp(U, -1.0, 1.0)
                rm = U.mean(dim=-1, keepdim=True)
                U = U - rm + rm.transpose(-1, -2)
                U = 0.5 * (U - U.transpose(-1, -2))
            C = 0.5 * (1.0 + U)
            max_err = (C.mean(dim=-1) - 0.5).abs().max(dim=-1).values
            P = torch.bmm(C, C) / float(n)
            v0_lc = torch.minimum(torch.tensor(frac_T, device=device), P[:, 0, :]).mean(dim=-1) - frac_T * (1.0 - frac_T)
            avg_lc = torch.minimum(torch.tensor(frac_T, device=device), P).mean(dim=(-1, -2)) - frac_T * (1.0 - frac_T)
            ok = max_err < 1e-10
            if ok.any():
                print(f"    T={frac_T:.2f} (exact Ux=0, valid={ok.sum().item()}/512): min PerVertex_LC={v0_lc[ok].min().item():+.6f} | min Avg_LC={avg_lc[ok].min().item():+.6e}", flush=True)
                out[f"tour_pervtx_T{frac_T}"] = {"per_vtx": v0_lc[ok].min().item(), "avg": avg_lc[ok].min().item()}

    # (iii) General-g Clique Subgraph Bound <1_{SxS}, min(P,P^T)>_X >= (p^2/2 - g)_+^2?
    print("\n  [4E-iii] General-g Clique Subgraph Bound <1_{SxS} * W, min(P,P^T)>_X vs (rho_S/2 - g)_+^2:", flush=True)
    B, n = 512, 12
    targets = torch.linspace(0.34, 0.495, B, device=device)
    torch.manual_seed(6666)
    tx = (torch.randn(B, n, device=device) * 0.5).requires_grad_(True)
    tg = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
    tu = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
    ts = (torch.randn(B, n, device=device) * 2.0).requires_grad_(True)
    opt = torch.optim.Adam([tx, tg, tu, ts], lr=0.06)
    for _ in range(400):
        opt.zero_grad()
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
        ct = core_tensors(C, G, x)
        ind = torch.sigmoid(ts)  # soft indicator of S
        E_cl = ct["W"] * ind.unsqueeze(2) * ind.unsqueeze(1)
        rho = (ct["xx"] * E_cl).sum(dim=(-1, -2))
        gap = (ct["xx"] * E_cl * ct["minP"]).sum(dim=(-1, -2)) - torch.clamp(0.5 * rho - ct["g"], min=0.0) ** 2
        (gap + 800.0 * ct["var_s"]).mean().backward()
        opt.step()
    with torch.no_grad():
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
        ct = core_tensors(C, G, x)
        ind = torch.sigmoid(ts)
        E_cl = ct["W"] * ind.unsqueeze(2) * ind.unsqueeze(1)
        rho = (ct["xx"] * E_cl).sum(dim=(-1, -2))
        gap = (ct["xx"] * E_cl * ct["minP"]).sum(dim=(-1, -2)) - torch.clamp(0.5 * rho - ct["g"], min=0.0) ** 2
        ok = ct["var_s"] < 1e-6
        if ok.any():
            print(f"    General-g clique SUB (valid={ok.sum().item()}/512): min gap = {gap[ok].min().item():+.8f}", flush=True)
            out["general_g_clique_sub"] = gap[ok].min().item()
    return out


def main():
    dev = require_cuda()
    t0 = time.time()
    out = {}
    out["4a"] = run_4a_gfree_psi(dev)
    out["4b_4c"] = run_4b_4c_layercake(dev)
    out["4d"] = run_4d_unequalized_nself(dev)
    out["4e"] = run_4e_proof_mechanisms(dev)
    with open("/content/coffee_drop_phase4_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPHASE 4 COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
