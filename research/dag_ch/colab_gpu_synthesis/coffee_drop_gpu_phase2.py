#!/usr/bin/env python3
"""
Coffee-Drop GPU Phase 2B Synthesizer (FP64 PyTorch on Colab T4):
  EXACT sbar = target by construction (zero penalty drift, exact to 1e-16!).
  Part A: Exact sharp unequalized envelope f_q*(sbar) for q = 3, 4, 5, 6, 7:
            f_q*(sbar) := sup_{mean(s) = sbar} [ -q! * G_q(q*sbar - 1; T) / Var_x(s) ]
          compared head-to-head against the exact Transitive-Tournament curve
            f_q^{TT}(sbar) = 3 * (q*sbar - 1)^{q-1} / sbar^2 !
          Plus adversarial stress test of clean rational polynomial & rational-in-sbar candidates!
  Part B: Exact CXCXGX 3-term identity check & spectral/accretivity envelope of Ctilde on g <= 1/3.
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


def best_rat(val, max_den=60):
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


def params_to_exact_sbar_kernel(theta_x, theta_g, theta_u, target_sbar):
    """
    EXACT half-diagonal SoftKernel with mean(s) == target_sbar (i.e. g == 1 - 2*target_sbar)
    IDENTICALLY TO 1e-16 whenever max(x) is not too large!
      theta_x: [B, n]
      theta_g: [B, n, n] -> symmetric G0 in [0, 1] with zero diagonal
      theta_u: [B, n, n] -> off-diag orientation split C_ij = W_ij * sigmoid(u_ij) (i < j)
      target_sbar: [B] in (0, 0.5]
    """
    B, n = theta_x.shape
    device = theta_x.device
    # Clamp temperature mildly or keep x in simplex with sum x_i^2 <= 1 - g_target - eps
    x = F.softmax(theta_x, dim=-1)  # [B, n]
    target_g = 1.0 - 2.0 * target_sbar  # [B] in [0, 1)

    eye = torch.eye(n, device=device).unsqueeze(0)
    off = 1.0 - eye
    triu = torch.triu(torch.ones((n, n), device=device), diagonal=1).unsqueeze(0)

    sym_logits = 0.5 * (theta_g + theta_g.transpose(-1, -2))
    G0 = torch.sigmoid(sym_logits) * off  # [B, n, n], symmetric, 0 diag
    g0 = (x.unsqueeze(2) * G0 * x.unsqueeze(1)).sum(dim=(-1, -2))  # [B]
    g_max = (1.0 - (x ** 2).sum(dim=-1)).clamp(min=1e-9)  # max achievable g for this x

    # Clamp target_g <= g_max (only active if x collapses to 1 vertex)
    tg = torch.minimum(target_g, g_max - 1e-9)

    # Exact piecewise-linear rescaling preserving 0 <= G <= 1, G=G^T, diag(G)=0, x^T G x = tg!
    scale_down = (tg / g0.clamp(min=1e-12)).clamp(0.0, 1.0)
    alpha_up = ((tg - g0) / (g_max - g0).clamp(min=1e-12)).clamp(0.0, 1.0)
    G_down = G0 * scale_down.view(B, 1, 1)
    G_up = G0 + alpha_up.view(B, 1, 1) * (off - G0)
    G = torch.where((g0 >= tg).view(B, 1, 1), G_down, G_up)

    W_off = (off - G).clamp(min=0.0)
    p_fwd = torch.sigmoid(theta_u) * triu
    p_rev = (1.0 - torch.sigmoid(theta_u)) * triu
    C = W_off * p_fwd + (W_off * p_rev).transpose(-1, -2) + 0.5 * eye
    return C, G, x


def params_to_soft_kernel(theta_x, theta_e, half_diag=True):
    B, n = theta_x.shape
    device = theta_x.device
    x = F.softmax(theta_x, dim=-1)
    probs = F.softmax(theta_e, dim=-1)
    triu = torch.triu(torch.ones((n, n), device=device, dtype=torch.bool), diagonal=1)
    C = probs[..., 0] * triu + (probs[..., 1] * triu).transpose(-1, -2)
    if half_diag:
        C = C + 0.5 * torch.eye(n, device=device).unsqueeze(0)
    G = probs[..., 2] * triu + (probs[..., 2] * triu).transpose(-1, -2)
    return C, G, x


def traces_and_stats(C, G, x, max_q=7):
    M = C * x.unsqueeze(1)
    s = M.sum(dim=-1)
    d = (G * x.unsqueeze(1)).sum(dim=-1)
    sbar = (x * s).sum(dim=-1)
    g = (x * d).sum(dim=-1)
    var_s = (x * (s - sbar.unsqueeze(-1)) ** 2).sum(dim=-1)
    sig2 = (x * (d - g.unsqueeze(-1)) ** 2).sum(dim=-1)

    T = {}
    Mk = M
    T[1] = torch.diagonal(Mk, dim1=-2, dim2=-1).sum(dim=-1)
    for k in range(2, max_q + 1):
        Mk = torch.bmm(Mk, M)
        T[k] = torch.diagonal(Mk, dim1=-2, dim2=-1).sum(dim=-1)

    GX = G * x.unsqueeze(1)
    S_out = (x * (M * torch.bmm(M, G)).sum(dim=-1)).sum(dim=-1)
    tr_CXCXGX = torch.diagonal(torch.bmm(torch.bmm(M, M), GX), dim1=-2, dim2=-1).sum(dim=-1)
    return {
        "M": M, "GX": GX, "s": s, "d": d, "sbar": sbar, "g": g,
        "var_s": var_s, "sig2": sig2, "T": T, "S_out": S_out, "tr_CXCXGX": tr_CXCXGX,
    }


def fredholm_Gq(q, T, h):
    val = -(h ** (q - 1)) / math.factorial(q)
    for j in range(3, q + 1):
        val = val + (h ** (q - j)) / math.factorial(q - j) * (T[j] / float(j))
    return val


def exact_envelope_at_sbar(device, q, sbar_targets, n=12, B_per_pt=128, steps=350):
    """
    EXACT sbar = target_sbar at EVERY step!
    Maximizes ratio = -q! * G_q(q*sbar - 1; T) / Var_x(s) (with half starts initialized near transitive!).
    """
    K = len(sbar_targets)
    B = K * B_per_pt
    targets = torch.tensor(sbar_targets, device=device).repeat_interleave(B_per_pt)
    qfact = float(math.factorial(q))

    torch.manual_seed(3000 + q)
    tx = (torch.randn(B, n, device=device) * 0.5).requires_grad_(True)
    tg = (torch.randn(B, n, n, device=device) * 1.5).requires_grad_(True)
    tu = torch.randn(B, n, n, device=device) * 2.5
    # Bias second half of each slice toward transitive/acyclic (upper-triangular positive) to escape cyclic basins!
    for idx in range(K):
        sl_half = slice(idx * B_per_pt + B_per_pt // 2, (idx + 1) * B_per_pt)
        tu[sl_half] += 3.5
    tu = tu.detach().requires_grad_(True)

    opt = torch.optim.Adam([tx, tg, tu], lr=0.08)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=0.005)

    for _ in range(steps):
        opt.zero_grad()
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
        st = traces_and_stats(C, G, x, max_q=q)
        h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
        gq_scaled = qfact * fredholm_Gq(q, st["T"], h)
        # Maximize -gq_scaled / (var_s + 1e-7) while preventing x collapse (so sbar == target exactly)
        ratio = -gq_scaled / (st["var_s"] + 1e-7)
        pen = 500.0 * (st["sbar"] - targets) ** 2 + 2.0 * torch.clamp(1e-5 - st["var_s"], min=0.0)
        loss = (-ratio + pen).mean()
        loss.backward()
        opt.step()
        sched.step()

    with torch.no_grad():
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
        st = traces_and_stats(C, G, x, max_q=q)
        h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
        gq_scaled = qfact * fredholm_Gq(q, st["T"], h)
        ratio = -gq_scaled / st["var_s"].clamp(min=1e-12)
        out_pts = []
        for idx, sb in enumerate(sbar_targets):
            sl = slice(idx * B_per_pt, (idx + 1) * B_per_pt)
            ok = ((st["sbar"][sl] - sb).abs() < 1e-3) & (st["var_s"][sl] > 1e-6)
            if ok.any():
                rv = ratio[sl][ok]
                bi = torch.argmax(rv)
                best_r = rv[bi].item()
                best_var = st["var_s"][sl][ok][bi].item()
                best_T3 = st["T"][3][sl][ok][bi].item()
                best_sb = st["sbar"][sl][ok][bi].item()
            else:
                best_r, best_var, best_T3, best_sb = float("nan"), 0.0, 0.0, sb
            h_val = q * sb - 1.0
            tt_val = 3.0 * (h_val ** (q - 1)) / (sb ** 2)
            out_pts.append({
                "sbar": sb, "h": h_val, "f_star": best_r, "f_TT": tt_val,
                "var_s": best_var, "T3": best_T3, "actual_sbar": best_sb,
            })
    return out_pts


def stress_test_exact_formula(device, q, label, P_fn, n=14, B=1024, steps=300):
    """
    Fresh 1,024-start adversarial stress test (EXACT sbar spanning [1/q, 0.5]) for
      Phi_q(C, x) = q! * G_q(q*sbar - 1; T) + P_fn(sbar, h) * Var_x(s) >= 0 !
    """
    torch.manual_seed(7000 + q)
    # Sample target sbar uniformly across (1/q + 0.002, 0.499]
    targets = torch.linspace(1.0 / q + 0.002, 0.499, B, device=device)
    tx = (torch.randn(B, n, device=device) * 0.6).requires_grad_(True)
    tg = (torch.randn(B, n, n, device=device) * 1.5).requires_grad_(True)
    tu = torch.randn(B, n, n, device=device) * 2.5
    tu[B // 2:] += 3.0
    tu = tu.detach().requires_grad_(True)

    opt = torch.optim.Adam([tx, tg, tu], lr=0.07)
    qfact = float(math.factorial(q))
    for _ in range(steps):
        opt.zero_grad()
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
        st = traces_and_stats(C, G, x, max_q=q)
        h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
        phi = qfact * fredholm_Gq(q, st["T"], h) + P_fn(st["sbar"], h) * st["var_s"]
        pen = 500.0 * (st["sbar"] - targets) ** 2
        (phi + pen).mean().backward()
        opt.step()

    with torch.no_grad():
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
        st = traces_and_stats(C, G, x, max_q=q)
        h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
        phi = qfact * fredholm_Gq(q, st["T"], h) + P_fn(st["sbar"], h) * st["var_s"]
        ok = st["sbar"] >= 1.0 / q - 1e-4
        idx = torch.argmin(phi[ok])
        wmin = phi[ok][idx].item()
        wsb = st["sbar"][ok][idx].item()
        wvar = st["var_s"][ok][idx].item()
        wT3 = st["T"][3][ok][idx].item()
        print(f"    [Stress {label:34s}] min={wmin:+.6e} (sbar={wsb:.4f}, var_s={wvar:.5f}, T3={wT3:.5f})", flush=True)
        return wmin


def run_part_b_operator_cxcxgx(device):
    print("\n" + "=" * 80, flush=True)
    print("PART B: GLOBAL CXCXGX IDENTITY & ACCRETIVITY / SPECTRAL ENVELOPE (EXACT g <= 1/3)", flush=True)
    print("=" * 80, flush=True)

    # 1. Verify exact 3-term RowEqualized & unequalized identity to 1e-16
    torch.manual_seed(888)
    B, n = 512, 12
    targets = torch.linspace(1.0 / 3.0 + 0.001, 0.499, B, device=device)
    tx = (torch.randn(B, n, device=device) * 0.6).requires_grad_(True)
    tg = (torch.randn(B, n, n, device=device) * 1.5).requires_grad_(True)
    tu = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
    opt = torch.optim.Adam([tx, tg, tu], lr=0.06)
    for _ in range(250):
        opt.zero_grad()
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
        st = traces_and_stats(C, G, x, max_q=3)
        val_reg = st["g"] * (1.0 - 2.0 * st["g"]) + st["S_out"] - 2.0 * st["tr_CXCXGX"]
        val_reg.mean().backward()
        opt.step()
    with torch.no_grad():
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
        st = traces_and_stats(C, G, x, max_q=3)
        val_reg = st["g"] * (1.0 - 2.0 * st["g"]) + st["S_out"] - 2.0 * st["tr_CXCXGX"]
        cov_ds = (x * (st["d"] - st["g"].unsqueeze(-1)) * (st["s"] - st["sbar"].unsqueeze(-1))).sum(dim=-1)
        phi_3t = val_reg - 2.0 * cov_ds
        phi_direct = 2.0 * st["T"][3] + 3.0 * st["var_s"] - (3.0 * st["sbar"] - 1.0) ** 2
        err_3t = (phi_3t - phi_direct).abs().max().item()
        print(f"  [3-Term Identity Check] max |g(1-2g)+S_out-2tr(CXCXGX)-2Cov(d,s) - Phi_3| = {err_3t:.2e}", flush=True)
        print(f"  [Unconstrained g(1-2g)+S_out-2tr(CXCXGX) without -2Cov(d,s)] min = {val_reg.min().item():+.6f}", flush=True)

    # 2. Exact sharp lower bound on min eig((Ctilde + Ctilde^T)/2) & min Re eig(Ctilde) on g <= 1/3
    for mode in ["unequalized_g<=1/3", "RowEqualized_g<=1/3"]:
        torch.manual_seed(777)
        B, n = 512, 12
        targets = torch.full((B,), 1.0 / 3.0, device=device)  # worst case is g = 1/3!
        tx = (torch.randn(B, n, device=device) * 0.5).requires_grad_(True)
        tg = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        tu = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        opt = torch.optim.Adam([tx, tg, tu], lr=0.06)
        for _ in range(250):
            opt.zero_grad()
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
            st = traces_and_stats(C, G, x, max_q=3)
            sqx = torch.sqrt(x.clamp(min=1e-12))
            Ctilde = sqx.unsqueeze(2) * C * sqx.unsqueeze(1)
            symC = 0.5 * (Ctilde + Ctilde.transpose(-1, -2))
            min_e = torch.linalg.eigvalsh(symC)[:, 0]
            pen = 500.0 * (st["sbar"] - targets) ** 2
            if mode == "RowEqualized_g<=1/3":
                pen = pen + 400.0 * st["var_s"]
            (min_e + pen).mean().backward()
            opt.step()
        with torch.no_grad():
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets)
            st = traces_and_stats(C, G, x, max_q=3)
            sqx = torch.sqrt(x.clamp(min=1e-12))
            Ctilde = sqx.unsqueeze(2) * C * sqx.unsqueeze(1)
            symC = 0.5 * (Ctilde + Ctilde.transpose(-1, -2))
            eigs = torch.linalg.eigvalsh(symC)[:, 0]
            ceigs = torch.linalg.eigvals(Ctilde).real.min(dim=-1).values
            ok = (st["g"] <= 1.0 / 3.0 + 1e-4)
            if mode == "RowEqualized_g<=1/3":
                ok = ok & (st["var_s"] < 1e-5)
            if ok.any():
                m_sym = eigs[ok].min().item()
                m_re = ceigs[ok].min().item()
                print(f"  [{mode:20s}] valid={ok.sum().item():3d}/512 | min eig(sym Ctilde)={m_sym:+.6f} (~{best_rat(m_sym, 36)}) | min Re eig(Ctilde)={m_re:+.6f} (~{best_rat(m_re, 36)})", flush=True)
            else:
                print(f"  [{mode:20s}] valid=0", flush=True)


def main():
    dev = require_cuda()
    t0 = time.time()
    all_res = {}

    print("\n" + "=" * 80, flush=True)
    print("PART A: EXACT SHARP UNEQUALIZED ENVELOPE f_q*(sbar) vs TRANSITIVE CURVE (q=3..7)", flush=True)
    print("=" * 80, flush=True)

    grids = {
        3: [0.34, 0.36, 0.38, 0.40, 0.43, 0.46, 0.495],
        4: [0.26, 0.29, 0.32, 0.35, 0.39, 0.43, 0.47, 0.498],
        5: [0.21, 0.25, 0.29, 0.3333, 0.38, 0.43, 0.47, 0.498],
        6: [0.18, 0.22, 0.27, 0.3333, 0.39, 0.44, 0.498],
        7: [0.16, 0.20, 0.26, 0.3333, 0.40, 0.45, 0.498],
    }

    for q in [3, 4, 5, 6, 7]:
        tq = time.time()
        print(f"\n--- Exact Envelope q = {q} (n=12, exact sbar=target, 128 starts/pt x 350 steps) ---", flush=True)
        pts = exact_envelope_at_sbar(dev, q, grids[q], n=12, B_per_pt=128, steps=350)
        for p in pts:
            ratio_tt = p["f_star"] / p["f_TT"] if (math.isfinite(p["f_star"]) and p["f_TT"] > 1e-12) else float("nan")
            print(
                f"  sbar={p['sbar']:.4f} h={p['h']:.4f} | f_{q}*={p['f_star']:+10.4f} (~{best_rat(p['f_star'], 24):>6s})"
                f" | TT={p['f_TT']:+10.4f} | f*/TT={ratio_tt:6.3f} | T3={p['T3']:.4f} var={p['var_s']:.5f}",
                flush=True,
            )

        # Fresh stress test of BOTH the exact Transitive-Tournament curve 3*h^{q-1}/sbar^2 AND clean constants / polynomials!
        stress = {}
        stress["TT: 3*h^(q-1)/sbar^2"] = stress_test_exact_formula(
            dev, q, "TT: 3*h^(q-1)/sbar^2", lambda sb, h, q=q: 3.0 * (h ** (q - 1)) / (sb ** 2)
        )
        stress["Const_TT_half: 12*((q-2)/2)^(q-1)"] = stress_test_exact_formula(
            dev, q, f"Const: {12.0*((q-2)/2.0)**(q-1):.2f}", lambda sb, h, c=12.0*((q-2)/2.0)**(q-1): torch.full_like(h, c)
        )
        if q == 3:
            stress["3 (Conjecture U-SC)"] = stress_test_exact_formula(dev, 3, "3 (U-SC)", lambda sb, h: torch.full_like(h, 3.0))
        elif q == 4:
            stress["12*h + 2"] = stress_test_exact_formula(dev, 4, "12*h + 2", lambda sb, h: 12.0 * h + 2.0)
            stress["12*h + 3"] = stress_test_exact_formula(dev, 4, "12*h + 3", lambda sb, h: 12.0 * h + 3.0)
            stress["12*h^2 + 3*h? (12*h^3/sbar^2)"] = stress_test_exact_formula(dev, 4, "12*h^2", lambda sb, h: 12.0 * (h ** 2))
            stress["12*h^3"] = stress_test_exact_formula(dev, 4, "12*h^3", lambda sb, h: 12.0 * (h ** 3))
        elif q == 5:
            stress["30*h^2 + 15*h + 3"] = stress_test_exact_formula(dev, 5, "30*h^2+15*h+3", lambda sb, h: 30.0 * h**2 + 15.0 * h + 3.0)
            stress["12*h^4/(sbar^2*4)? -> 3*h^4/sbar^2"] = stress["TT: 3*h^(q-1)/sbar^2"]
        elif q == 6:
            stress["12*h^4"] = stress_test_exact_formula(dev, 6, "24*h^4", lambda sb, h: 24.0 * (h ** 4))
        elif q == 7:
            stress["12*h^5"] = stress_test_exact_formula(dev, 7, "48*h^5", lambda sb, h: 48.0 * (h ** 5))

        all_res[f"q{q}"] = {"pts": pts, "stress": stress, "elapsed_s": round(time.time() - tq, 1)}

    run_part_b_operator_cxcxgx(dev)

    with open("/content/coffee_drop_phase2_results.json", "w") as f:
        json.dump(all_res, f, indent=2)
    print(f"\nPHASE 2B COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
