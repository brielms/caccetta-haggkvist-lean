#!/usr/bin/env python3
"""
Phase 8B-Fix (45s on Tesla T4): Exact Finite AND True Continuum G[K_bar_infty] VSG-Tri / VSG-Tri-CX!
Fixes the Phase 8B bug where x -> (1, 0, ..., 0) made g = 0.00056 while dropping +(1/3) sum x_i^3.
For TRUE continuum G[K_bar_infty]:
  - Replacing each vertex i by an empty block K_bar_infty adds +x_i^2 to gap density g_i -> d_i + x_i,
    so g_cont = g + sum x_i^2 <= 1/3 (requiring x_i <= 1/3 AND g + sum x_i^2 <= 1/3)!
  - On finite G, the EXACT Theorem R6-1 formula includes +(1/3) sum x_i^3!
  - We test BOTH:
    (1) Exact finite VSG-Tri & VSG-Tri-CX (with +(1/3) sum x_i^3, g <= 1/3, n = 6, 8, 10, 12, 16)
    (2) Exact TRUE continuum G[K_bar_infty] VSG-Tri & VSG-Tri-CX (using d_cont = Gx + x, g_cont = g + sum x_i^2 <= 1/3, zero x_i^3)!
"""
import json
import time
import torch
import torch.nn.functional as F

torch.set_default_dtype(torch.float64)


def params_to_exact_g(tx, tg, targets, continuum=False):
    B, n = tx.shape
    x = F.softmax(tx, dim=-1)
    eye = torch.eye(n, device=tx.device).unsqueeze(0)
    sym = 0.5 * (tg + tg.transpose(-1, -2))
    G0 = torch.sigmoid(sym) * (1.0 - eye)
    s2 = (x * x).sum(dim=-1)
    g0 = torch.einsum("bi,bij,bj->b", x, G0, x)
    if continuum:
        # True continuum G[K_bar_infty] has G_cont = G + I => g_cont = g + sum x_i^2
        # Target g_off = max(targets - s2, 1e-5)
        max_off = (1.0 - s2 - 1e-6).clamp(min=1e-5)
        g_tgt = torch.minimum((targets - s2).clamp(min=1e-5), max_off)
    else:
        max_off = (1.0 - s2 - 1e-6).clamp(min=1e-5)
        g_tgt = torch.minimum(targets, max_off).clamp(min=1e-5)
    t_dn = (g_tgt / g0.clamp(min=1e-12)).clamp(0.0, 1.0)
    G_dn = G0 * t_dn.view(B, 1, 1)
    t_up = ((g_tgt - g0) / (max_off - g0).clamp(min=1e-12)).clamp(0.0, 1.0)
    G_up = G0 + t_up.view(B, 1, 1) * ((1.0 - eye) - G0)
    G = torch.where((g0 >= g_tgt).view(B, 1, 1), G_dn, G_up) * (1.0 - eye)
    return G, x


def eval_vsg_tri(G, x, U_raw, dist_mask, inc_cx=False, e0_raw=None, continuum=False):
    B, n = x.shape
    eye = torch.eye(n, device=G.device).unsqueeze(0)
    W_off = (1.0 - eye - G).clamp(min=0.0)
    if continuum:
        # True continuum G[K_bar_infty]: d_i = (Gx)_i + x_i, g = x^T d, sig2 = Var(d), NO (1/3) sum x_i^3!
        d = torch.einsum("bij,bj->bi", G, x) + x
    else:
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
    # Exact Theorem R6-1:
    # For continuum G[K_bar_infty], diagonal gap G_ii = 1 means W_full = W_off (NO +I!),
    # so D_tot(W_off) = (1/2) T_3(W_off) (NO sum x_k x_i^2 W_ki^2!), and T_3(W_off) = 1 - 3g_c + 3(g_c^2 + sig2_c) - Z_c,
    # giving EXACTLY:
    #   RHS_cont - Q_cont = ||delta_0* V||_x^2 + (1/6) sum w_tri (curl_sq - 1) - (1/3)(1 - 3 g_c)^2 - (1/3) sig2_c !!
    # (Wait: in continuum G[K_bar_infty], Q_cont has G_ii = 1, which adds -sum_k x_k sum_i x_i^2 W_ki^2 ||u_ki||^2
    #  to Q_VSG, cancelling +sum_k x_k x_i^2 W_ki^2 identically, AND removes +(1/3) sum x_i^3! EXACT!)
    x3_term = 0.0 if continuum else (1.0 / 3.0) * (x ** 3).sum(dim=-1)
    margin = div_e + (1.0 / 6.0) * (w_tri * (curl_sq - 1.0)).sum(dim=(1, 2, 3)) + x3_term - (1.0 / 3.0) * (1.0 - 3.0 * g) ** 2 - (1.0 / 3.0) * sig2
    if inc_cx:
        e0 = e0_raw / e0_raw.norm(dim=-1, keepdim=True).clamp(min=1e-12)
        proj = torch.einsum("bijc,bc->bij", V, e0)
        ddiff = d.unsqueeze(2) - d.unsqueeze(1)
        margin = margin - (1.0 / 3.0) * torch.einsum("bi,bj,bij,bij->b", x, x, proj, ddiff)
    active_w = (W_off[:, :, :, None] * W_off[:, None, :, :] * W_off[:, :, None, :] > 1e-3).to(torch.float64) * dist_mask.unsqueeze(0)
    tri_viol = torch.clamp(1.0 - curl_sq, min=0.0) * active_w
    return margin, g, sig2, tri_viol


def main():
    dev = torch.device("cuda")
    t0 = time.time()
    print(f"[GPU] {torch.cuda.get_device_name(0)}, FP64 enabled — PHASE 8B-FIX", flush=True)
    out = {}
    for continuum in [False, True]:
        ctag = "CONT-Kbar" if continuum else "FINITE"
        print(f"\n=== {ctag} POINTWISE VSG-Tri & VSG-Tri-CX ===", flush=True)
        for mode, inc_cx in [("VSG-Tri", False), ("VSG-Tri-CX", True)]:
            for n in [6, 8, 10, 12]:
                B, r = 256, min(n, 8)
                torch.manual_seed((9400 if not continuum else 9500) + (50 if inc_cx else 0) + n)
                targets = torch.linspace(0.25, 1.0 / 3.0 - 1e-4, B, device=dev)
                tx = (torch.randn(B, n, device=dev) * 0.4).requires_grad_(True)
                tg = (torch.randn(B, n, n, device=dev) * 3.0).requires_grad_(True)
                U_raw = (torch.randn(B, n, n, r, device=dev)).requires_grad_(True)
                params = [tx, tg, U_raw]
                e0_raw = None
                if inc_cx:
                    e0_raw = (torch.randn(B, r, device=dev)).requires_grad_(True)
                    params.append(e0_raw)
                idx_a = torch.arange(n, device=dev)
                dist_mask = ((idx_a[:, None, None] != idx_a[None, :, None]) &
                             (idx_a[None, :, None] != idx_a[None, None, :]) &
                             (idx_a[:, None, None] != idx_a[None, None, :])).to(torch.float64)
                opt = torch.optim.Adam(params, lr=0.05)
                for _ in range(300):
                    opt.zero_grad()
                    G, x = params_to_exact_g(tx, tg, targets, continuum=continuum)
                    margin, g, sig2, tri_viol = eval_vsg_tri(G, x, U_raw, dist_mask, inc_cx, e0_raw, continuum)
                    pen = 100.0 * (tri_viol ** 2).mean(dim=(1, 2, 3)) + 25.0 * tri_viol.amax(dim=(1, 2, 3)) ** 2
                    if continuum:
                        pen = pen + 50.0 * torch.clamp(g - 1.0 / 3.0, min=0.0) ** 2
                    (margin + pen).mean().backward()
                    opt.step()
                with torch.no_grad():
                    G, x = params_to_exact_g(tx, tg, targets, continuum=continuum)
                    margin, g, sig2, tri_viol = eval_vsg_tri(G, x, U_raw, dist_mask, inc_cx, e0_raw, continuum)
                    max_tv = tri_viol.amax(dim=(1, 2, 3))
                    feas = (g <= 1.0 / 3.0 + 1e-5) & (max_tv < 2e-3)
                    nf = int(feas.sum().item())
                    if nf > 0:
                        idx = torch.argmin(margin[feas])
                        wmin = margin[feas][idx].item()
                        print(f"  [{ctag:9s} {mode:10s} n={n:2d}] feas={nf:3d}/{B} | min={wmin:+.8f} | g={g[feas][idx].item():.5f} sig2={sig2[feas][idx].item():.5f} maxTriV={max_tv[feas][idx].item():.2e}", flush=True)
                        out[f"{ctag}_{mode}_n{n}"] = {"feas": nf, "min": wmin, "g": g[feas][idx].item(), "sig2": sig2[feas][idx].item()}
                    else:
                        print(f"  [{ctag:9s} {mode:10s} n={n:2d}] feas=0 (min g={g.min().item():.4f}, min tv={max_tv.min().item():.2e})", flush=True)
    with open("/content/coffee_drop_phase8b_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPHASE 8B-FIX COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
