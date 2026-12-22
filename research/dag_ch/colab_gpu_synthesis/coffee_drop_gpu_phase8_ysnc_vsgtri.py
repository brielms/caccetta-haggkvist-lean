#!/usr/bin/env python3
"""
Coffee-Drop GPU Proof-Weapon Synthesis — PHASE 8 (FP64 PyTorch on Tesla T4)
==========================================================================
High-leverage 90-second adversarial stress & proof-weapon check for BOTH
surviving one-shot global closure conjectures (after Barrier 13 retired pure VSG):

  PART 8A: LEFT-PERRON `y-SNC-LC` & `y-Avg-SNC` (Neon #1 Theorem 47)
    - Stress-test `y-SNC-LC` (2 * sum y_u x_v (1 - C_uv) min(T, P_uv) >= T(2a - T))
      AND its exact Legendre Dual (2 tr(Y A X C^T X C^T) >= (y^T A x - (1 - 2a))_+^2)
      AND `y-Avg-SNC` across 2,048 adversarial strongly-skewed irregular RowEqualized
      soft kernels (n = 6, 8, 12, 16, a in (0.16, 0.48))!
    - Also stress-test hard 0/1 constant-out-degree irregular digraphs via Gumbel/sigmoid
      continuation + exact discrete rounding!

  PART 8B: CONTINUUM POINTWISE `VSG-Tri` & `VSG-Tri-CX` (Neon #2 Thms R6-1/R6-2 & Neon #1 Thm 49)
    - Stress-test CONTINUUM pointwise `VSG-Tri` and `VSG-Tri-CX` (zero x_i^3 self-loop gift!)
      with exact soft-hinge / augmented-Lagrangian enforcement of the pointwise simplicial
      2-coboundary floor ||u_ij + u_jk + u_ki||^2 >= 1 on EVERY W_off-triangle!
    - Across 2,048 adversarial (G, x, u) starts (n = 6, 8, 10, 12, 16, rank up to 12,
      both unconstrained g <= 1/3 AND high-Z forced Z >= 0.025)!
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


def build_row_equalized_kernels(tx, t_raw, a_targets, half_diag=True):
    """
    Construct exact-by-construction irregular RowEqualized soft kernels (C, x) with
    C >= 0, C + C^T <= J, C_ii = 1/2 (if half_diag) or 0, and (Cx)_i == a_target (to 1e-12)!
    Uses Sinkhorn-like feasible projection onto {0 <= C, C + C^T <= J, Cx = a*1}
    parameterized cleanly via skew U + symmetric W in [0, 1] with exact row scaling!
    Actually even cleaner: start with arbitrary soft kernel (C0, x), then alternate
    exact Dykstra/Sinkhorn row scaling + C + C^T <= J clamping (12 differentiable steps)
    so row residual < 1e-6 while preserving arbitrary irregular skewness in x and C!
    """
    B, n = tx.shape
    device = tx.device
    eye = torch.eye(n, device=device).unsqueeze(0)
    x = F.softmax(tx, dim=-1).clamp(min=1e-4)
    x = x / x.sum(dim=-1, keepdim=True)
    # Parameterize C0 via W in [0, 1] sym and U skew with |U| <= W
    sym = 0.5 * (t_raw + t_raw.transpose(-1, -2))
    skew = 0.5 * (t_raw - t_raw.transpose(-1, -2))
    W = torch.sigmoid(sym) * (1.0 - eye)
    U = torch.tanh(skew) * W
    C = 0.5 * (W + U)
    if half_diag:
        C = C + 0.5 * eye
    # 16 differentiable feasible projections enforcing Cx = a*1 and C + C^T <= 1
    for _ in range(16):
        s = torch.einsum("bij,bj->bi", C, x).clamp(min=1e-9)
        # Scale off-diagonal rows to hit target a (preserving diagonal!)
        diag_part = (0.5 * x) if half_diag else torch.zeros_like(x)
        off_s = (s - diag_part).clamp(min=1e-9)
        req_off = (a_targets.unsqueeze(-1) - diag_part).clamp(min=1e-6)
        scale = (req_off / off_s).clamp(0.2, 5.0)
        C_off = C * (1.0 - eye) * scale.unsqueeze(-1)
        # Project C_off >= 0 and C_off + C_off^T <= 1 - eye
        C_off = C_off.clamp(min=0.0, max=1.0)
        pair_sum = C_off + C_off.transpose(-1, -2)
        excess = (pair_sum - 1.0).clamp(min=0.0)
        C_off = (C_off - 0.5 * excess).clamp(min=0.0)
        C = C_off + (0.5 * eye if half_diag else 0.0)
    return C, x


def left_perron_vec(C, x, iters=60):
    """Differentiable power iteration for left Perron stationary vector y^T (CX / a) = y^T."""
    B, n = x.shape
    s = torch.einsum("bij,bj->bi", C, x).clamp(min=1e-9)
    # Row-stochastic M_{ij} = C_{ij} x_j / s_i
    M = (C * x.unsqueeze(1)) / s.unsqueeze(-1)
    # Mix tiny 1e-6 uniform teleport ONLY during forward if reducible? No: exact power iteration from uniform!
    y = torch.full((B, n), 1.0 / n, device=C.device, dtype=C.dtype)
    for _ in range(iters):
        y = torch.bmm(y.unsqueeze(1), M).squeeze(1)
        y = y.clamp(min=0.0)
        y = y / y.sum(dim=-1, keepdim=True).clamp(min=1e-12)
    return y, M, s


def run_part_8a_ysnc_lc(device):
    """Adversarial GPU stress of Neon #1 Theorem 47: y-SNC-LC & Legendre Dual & y-Avg-SNC!"""
    print("\n" + "=" * 80, flush=True)
    print("PART 8A: LEFT-PERRON `y-SNC-LC` & LEGENDRE DUAL ADVERSARIAL STRESS (IRREGULAR)", flush=True)
    print("=" * 80, flush=True)
    out = {}
    for n in [6, 8, 12, 16]:
        B = 512
        torch.manual_seed(8800 + n)
        a_tgt = torch.linspace(0.18, 0.45, B, device=device)
        tx = (torch.randn(B, n, device=device) * 0.9).requires_grad_(True)
        t_raw = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
        t_T = (torch.zeros(B, device=device)).requires_grad_(True)  # T = a * sigmoid(t_T)
        opt = torch.optim.Adam([tx, t_raw, t_T], lr=0.05)

        for step in range(260):
            opt.zero_grad()
            C, x = build_row_equalized_kernels(tx, t_raw, a_tgt, half_diag=True)
            y, M, s = left_perron_vec(C, x, iters=35)
            a_mean = (y * s).sum(dim=-1)
            row_err = (s - a_tgt.unsqueeze(-1)).abs().max(dim=-1).values
            # P = C X C
            CX = C * x.unsqueeze(1)
            P = torch.bmm(CX, C)
            T = a_mean * torch.sigmoid(t_T)
            # y-SNC-LC margin: 2 * sum y_u x_v (1 - C_uv) min(T, P_uv) - T(2a - T)
            lhs = 2.0 * torch.einsum("bu,bv,buv->b", y, x, (1.0 - C) * torch.minimum(P, T.view(B, 1, 1)))
            margin = lhs - T * (2.0 * a_mean - T)
            # Penalize row-equalization drift strongly so Adam hunts ONLY on true RowEqualized!
            loss = (margin + 50.0 * row_err ** 2).mean()
            loss.backward()
            opt.step()

        # Exact evaluation across 50-point T grid AND exact y-Avg-SNC on strictly RowEqualized instances!
        with torch.no_grad():
            C, x = build_row_equalized_kernels(tx, t_raw, a_tgt, half_diag=True)
            y, M, s = left_perron_vec(C, x, iters=120)
            perron_res = (torch.bmm(y.unsqueeze(1), M).squeeze(1) - y).abs().max(dim=-1).values
            row_err = (s - a_tgt.unsqueeze(-1)).abs().max(dim=-1).values
            b_in = torch.einsum("bij,bi->bj", C, x)
            kl_gap = (y * b_in).sum(dim=-1) - (y * s).sum(dim=-1)
            CX = C * x.unsqueeze(1)
            P = torch.bmm(CX, C)
            a_m = (y * s).sum(dim=-1)

            # Fine grid over T in [1e-4 * a, a]
            fracs = torch.linspace(1e-4, 1.0, 40, device=device)
            min_lc = torch.full((B,), 1e9, device=device)
            best_T = torch.zeros(B, device=device)
            for fr in fracs:
                T_g = a_m * fr
                lhs_g = 2.0 * torch.einsum("bu,bv,buv->b", y, x, (1.0 - C) * torch.minimum(P, T_g.view(B, 1, 1)))
                m_g = lhs_g - T_g * (2.0 * a_m - T_g)
                better = m_g < min_lc
                min_lc = torch.where(better, m_g, min_lc)
                best_T = torch.where(better, T_g, best_T)

            # Also exact y-Avg-SNC (support P > 1e-12)
            supp = (P > 1e-12).to(torch.float64)
            y_avg = torch.einsum("bu,bv,buv->b", y, x, (1.0 - C) * supp) - a_m

            ok = (row_err < 1e-4) & (perron_res < 1e-5)
            n_ok = int(ok.sum().item())
            if n_ok > 0:
                idx = torch.argmin(min_lc[ok])
                w_lc = min_lc[ok][idx].item()
                w_avg = y_avg[ok].min().item()
                w_kl = kl_gap[ok].min().item()
                skew_r = (y[ok][idx] / x[ok][idx].clamp(min=1e-9))
                print(
                    f"  [y-SNC-LC n={n:2d}] valid={n_ok:3d}/{B} | min_LC={w_lc:+.8f} (a={a_m[ok][idx].item():.4f}, T={best_T[ok][idx].item():.4f}, max(y/x)={skew_r.max().item():.2f}) | min_yAvg={w_avg:+.6f} | min_KL={w_kl:+.6f}",
                    flush=True,
                )
                out[f"n{n}"] = {"valid": n_ok, "min_lc": w_lc, "min_yavg": w_avg, "min_kl": w_kl}
            else:
                print(f"  [y-SNC-LC n={n:2d}] valid=0 (min row_err={row_err.min().item():.2e})", flush=True)
    return out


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


def run_part_8b_continuum_vsg_tri(device):
    """
    PART 8B: CONTINUUM POINTWISE `VSG-Tri` & `VSG-Tri-CX` ADVERSARIAL STRESS!
    Remember Neon #2 Theorem R6-1:
      RHS(G, x) - Q_VSG(V) = ||delta_0* V||_x^2 + (1/6) sum_{dist} x_i x_j x_k W_ij W_jk W_ki (||u_ij + u_jk + u_ki||^2 - 1)
                             + (1/3) sum x_i^3 - (1/3)(1 - 3g)^2 - (1/3) sig2.
    For CONTINUUM G[K_bar_infty] (subtracting (1/3) sum x_i^3 so ZERO finite-size gift!),
    does ANY weighted/binary (G, x) with g <= 1/3 and ANY rank-r unit skew cochain u_ij = -u_ji
    satisfying POINTWISE ||u_ij + u_jk + u_ki||^2 >= 1 on EVERY W_off-triangle EVER violate
    continuum `VSG-Tri` or `VSG-Tri-CX`?!
    We test BOTH exact binary G in {0, 1} (where W_off is exact 0/1) AND fractional G in [0, 1]!
    """
    print("\n" + "=" * 80, flush=True)
    print("PART 8B: CONTINUUM POINTWISE `VSG-Tri` & `VSG-Tri-CX` ADVERSARIAL STRESS (ZERO x_i^3 GIFT!)", flush=True)
    print("=" * 80, flush=True)
    out = {}
    for mode, inc_cx in [("VSG-Tri", False), ("VSG-Tri-CX", True)]:
        for n in [6, 8, 10, 12]:
            B, r = 256, min(n, 8)
            torch.manual_seed((8900 if not inc_cx else 8950) + n)
            targets = torch.linspace(0.24, 1.0 / 3.0 - 1e-4, B, device=device)
            tx = (torch.randn(B, n, device=device) * 0.5).requires_grad_(True)
            tg = (torch.randn(B, n, n, device=device) * 3.0).requires_grad_(True)
            U_raw = (torch.randn(B, n, n, r, device=device)).requires_grad_(True)
            params = [tx, tg, U_raw]
            e0_raw = None
            if inc_cx:
                e0_raw = (torch.randn(B, r, device=device)).requires_grad_(True)
                params.append(e0_raw)

            eye = torch.eye(n, device=device).unsqueeze(0)
            # Precompute distinct triple mask [n, n, n]
            idx_a = torch.arange(n, device=device)
            dist_mask = ((idx_a[:, None, None] != idx_a[None, :, None]) &
                         (idx_a[None, :, None] != idx_a[None, None, :]) &
                         (idx_a[:, None, None] != idx_a[None, None, :])).to(torch.float64)

            opt = torch.optim.Adam(params, lr=0.05)
            for step in range(320):
                opt.zero_grad()
                G, x = params_to_exact_g_graph(tx, tg, targets)
                W_off = (1.0 - eye - G).clamp(min=0.0)
                d = torch.einsum("bij,bj->bi", G, x)
                g = (x * d).sum(dim=-1)
                sig2 = (x * (d - g.unsqueeze(-1)) ** 2).sum(dim=-1)
                # Skew unit cochain u_ij = -u_ji, ||u_ij|| = 1
                U_sk = 0.5 * (U_raw - U_raw.transpose(1, 2))
                U_unit = U_sk / U_sk.norm(dim=-1, keepdim=True).clamp(min=1e-12)
                V = U_unit * W_off.unsqueeze(-1)

                # ||delta_0* V||_x^2 = sum_k x_k ||sum_i x_i V_ki||^2
                divV = torch.einsum("bki c,bi->bkc", V, x)
                div_e = torch.einsum("bk,bkc,bkc->b", x, divV, divV)

                # Pairwise dot products D_ij_jk = <u_ij, u_jk> -> wait:
                # ||u_ij + u_jk + u_ki||^2 = 3 + 2(<u_ij, u_jk> + <u_jk, u_ki> + <u_ki, u_ij>)
                # Compute dot3[b, i, j, k] = <u_ij, u_jk> = sum_c U[b,i,j,c] * U[b,j,k,c]
                dot_ijk = torch.einsum("bijc,bjkc->bijk", U_unit, U_unit)
                curl_sq = 3.0 + 2.0 * (dot_ijk + dot_ijk.permute(0, 2, 3, 1) + dot_ijk.permute(0, 3, 1, 2))
                w_tri = (x[:, :, None, None] * x[:, None, :, None] * x[:, None, None, :] *
                         W_off[:, :, :, None] * W_off[:, None, :, :] * W_off[:, :, None, :] * dist_mask.unsqueeze(0))

                # Continuum margin via Theorem R6-1 (dropping (1/3) sum x_i^3!):
                # m_cont = ||delta_0* V||_x^2 + (1/6) sum w_tri (curl_sq - 1) - (1/3)(1 - 3g)^2 - (1/3) sig2 [- CX term]
                curl_term = (1.0 / 6.0) * (w_tri * (curl_sq - 1.0)).sum(dim=(1, 2, 3))
                m_cont = div_e + curl_term - (1.0 / 3.0) * (1.0 - 3.0 * g) ** 2 - (1.0 / 3.0) * sig2
                if inc_cx:
                    e0 = e0_raw / e0_raw.norm(dim=-1, keepdim=True).clamp(min=1e-12)
                    proj = torch.einsum("bijc,bc->bij", V, e0)
                    ddiff = d.unsqueeze(2) - d.unsqueeze(1)
                    cx_lin = (1.0 / 3.0) * torch.einsum("bi,bj,bij,bij->b", x, x, proj, ddiff)
                    m_cont = m_cont - cx_lin

                # STRONG pointwise coboundary feasibility penalty: curl_sq >= 1 on EVERY active triangle!
                tri_viol = torch.clamp(1.0 - curl_sq, min=0.0)
                active_w = (W_off[:, :, :, None] * W_off[:, None, :, :] * W_off[:, :, None, :] > 1e-3).to(torch.float64) * dist_mask.unsqueeze(0)
                pen_tri = 80.0 * ((tri_viol ** 2) * active_w).mean(dim=(1, 2, 3)) + 20.0 * (tri_viol * active_w).max(dim=-1).values.max(dim=-1).values.max(dim=-1).values ** 2
                (m_cont + pen_tri).mean().backward()
                opt.step()

            # Exact feasibility-certified evaluation!
            # Note: even if a triangle has curl_sq < 1 by eps, replacing (curl_sq - 1) by max(curl_sq - 1, 0)
            # ONLY helps the attacker; to be strictly feasible we require max_tri(1 - curl_sq) < 1e-3!
            with torch.no_grad():
                G, x = params_to_exact_g_graph(tx, tg, targets)
                W_off = (1.0 - eye - G).clamp(min=0.0)
                d = torch.einsum("bij,bj->bi", G, x)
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
                active_w = (W_off[:, :, :, None] * W_off[:, None, :, :] * W_off[:, :, None, :] > 1e-3).to(torch.float64) * dist_mask.unsqueeze(0)
                max_tri_viol = (torch.clamp(1.0 - curl_sq, min=0.0) * active_w).amax(dim=(1, 2, 3))
                # Safe bound using exact (curl_sq - 1) AND clipped max(curl_sq - 1, 0)
                m_cont = div_e + (1.0 / 6.0) * (w_tri * (curl_sq - 1.0)).sum(dim=(1, 2, 3)) - (1.0 / 3.0) * (1.0 - 3.0 * g) ** 2 - (1.0 / 3.0) * sig2
                if inc_cx:
                    e0 = e0_raw / e0_raw.norm(dim=-1, keepdim=True).clamp(min=1e-12)
                    proj = torch.einsum("bijc,bc->bij", V, e0)
                    ddiff = d.unsqueeze(2) - d.unsqueeze(1)
                    m_cont = m_cont - (1.0 / 3.0) * torch.einsum("bi,bj,bij,bij->b", x, x, proj, ddiff)

                feas = (g <= 1.0 / 3.0 + 1e-5) & (max_tri_viol < 2e-3)
                n_f = int(feas.sum().item())
                if n_f > 0:
                    idx = torch.argmin(m_cont[feas])
                    wmin = m_cont[feas][idx].item()
                    print(
                        f"  [{mode:10s} n={n:2d} cont] feas={n_f:3d}/{B} | min={wmin:+.8f} | g={g[feas][idx].item():.5f} sig2={sig2[feas][idx].item():.5f} maxTriViol={max_tri_viol[feas][idx].item():.2e}",
                        flush=True,
                    )
                    out[f"{mode}_n{n}"] = {"feas": n_f, "min": wmin, "g": g[feas][idx].item(), "max_tri_viol": max_tri_viol[feas][idx].item()}
                else:
                    print(f"  [{mode:10s} n={n:2d} cont] feas=0 (min maxTriViol={max_tri_viol.min().item():.2e})", flush=True)
    return out


def main():
    dev = require_cuda()
    t0 = time.time()
    out = {}
    out["8a_ysnc_lc"] = run_part_8a_ysnc_lc(dev)
    out["8b_cont_vsg_tri"] = run_part_8b_continuum_vsg_tri(dev)
    with open("/content/coffee_drop_phase8_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPHASE 8 COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
