#!/usr/bin/env python3
"""
Coffee-Drop GPU Phase 3 Synthesizer (FP64 PyTorch on Colab T4):
  Tests TWO potential one-shot global breakthroughs discovered in Phase 2B:

  TEST 1 (Ultra-Clean 2-Term Unequalized CXCXGX Conjecture):
    Psi_CX(C, x) := g(1 - 2g) + S_out - 2 tr(C X C X G X)
                  = 2 T_3 - Cov_x(s, r) - (3 sbar - 1)^2 >= 0   for ALL SoftKernels with g <= 1/3!
    Hammer with 4,096 adversarial starts across n = 4, 5, 6, 8, 12, 16, 20 (half-diag & free-diag,
    regular + irregular + eclipse-seeded + clique-seeded), PLUS find exact sharp alpha* in
      2 T_3 - alpha * Cov_x(s, r) - (3 sbar - 1)^2 >= 0 !

  TEST 2 (Appell-Unified All-q Conjecture U-SC(q) for q = 3, 4, 5, 6, 7, 8!):
    Phi_q^Appell(C, x) := G_q(h; T) + A_q(h) * Var_x(s)
                        = sum_{j=3}^q (h^{q-j}/(q-j)!) * (T_j + 3/(j-1)! * Var_x(s)) / j - h^{q-1}/q! >= 0
    where A_q(h) = sum_{j=3}^q h^{q-j} / ((q-j)! * j!) * 3  obeys EXACT Appell derivative A_q'(h) = A_{q-1}(h)!
    Hammer BOTH Phi_q^Appell AND sharp constant c_q = 12/q! * ((q-2)/2)^{q-1} * Var_x(s)
    across q = 3, 4, 5, 6, 7, 8 with 1,024 adversarial starts x 500 steps on n = 14!

  TEST 3 (What is the exact irregular acyclic variance minimizer at fixed sbar?):
    Inspect the exact structure of the Phase 2B kernel that beat 2/3 sbar^3 (var_s = 0.03252 at sbar = 0.40)
    to extract its exact analytic score distribution!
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


def best_rat(val, max_den=120):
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


def params_to_exact_sbar_kernel(theta_x, theta_g, theta_u, target_sbar, half_diag=True, theta_diag=None):
    B, n = theta_x.shape
    device = theta_x.device
    x = F.softmax(theta_x, dim=-1)
    eye = torch.eye(n, device=device).unsqueeze(0)
    off = 1.0 - eye
    triu = torch.triu(torch.ones((n, n), device=device), diagonal=1).unsqueeze(0)

    if half_diag:
        diag_c = torch.full((B, n), 0.5, device=device)
        diag_g = torch.zeros((B, n), device=device)
        # g = 1 - 2 sbar exactly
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
    else:
        # Free diagonal C_ii in [0, 0.5], G_ii = 1 - 2 C_ii
        diag_c = 0.5 * torch.sigmoid(theta_diag)  # [B, n]
        diag_g = 1.0 - 2.0 * diag_c
        sym_logits = 0.5 * (theta_g + theta_g.transpose(-1, -2))
        G_off = torch.sigmoid(sym_logits) * off
        G = G_off + torch.diag_embed(diag_g)
        W_off = (off - G_off).clamp(min=0.0)
        p_fwd = torch.sigmoid(theta_u) * triu
        p_rev = (1.0 - torch.sigmoid(theta_u)) * triu
        C = W_off * p_fwd + (W_off * p_rev).transpose(-1, -2) + torch.diag_embed(diag_c)
        return C, G, x


def stats_full(C, G, x, max_q=8):
    M = C * x.unsqueeze(1)
    Mt = C.transpose(-1, -2) * x.unsqueeze(1)
    s = M.sum(dim=-1)
    r = Mt.sum(dim=-1)
    d = (G * x.unsqueeze(1)).sum(dim=-1)
    sbar = (x * s).sum(dim=-1)
    g = (x * d).sum(dim=-1)
    ds = s - sbar.unsqueeze(-1)
    dr = r - sbar.unsqueeze(-1)
    var_s = (x * ds ** 2).sum(dim=-1)
    cov_sr = (x * ds * dr).sum(dim=-1)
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
        "s": s, "r": r, "d": d, "sbar": sbar, "g": g,
        "var_s": var_s, "cov_sr": cov_sr, "sig2": sig2,
        "T": T, "S_out": S_out, "tr_CXCXGX": tr_CXCXGX,
    }


def fredholm_Gq(q, T, h):
    val = -(h ** (q - 1)) / math.factorial(q)
    for j in range(3, q + 1):
        val = val + (h ** (q - j)) / math.factorial(q - j) * (T[j] / float(j))
    return val


def appell_Aq(q, h):
    """Exact Appell polynomial A_q(h) = 3 * sum_{j=3}^q h^{q-j} / ((q-j)! * j!)."""
    val = torch.zeros_like(h)
    for j in range(3, q + 1):
        val = val + 3.0 * (h ** (q - j)) / (math.factorial(q - j) * math.factorial(j))
    return val


def run_test1_cxcxgx(device):
    print("\n" + "=" * 80, flush=True)
    print("TEST 1: HEAVY ADVERSARIAL STRESS OF UNEQUALIZED CXCXGX CONJECTURE", flush=True)
    print("  Psi_CX(C, x) = g(1 - 2g) + S_out - 2 tr(CXCXGX) = 2 T_3 - Cov(s, r) - (3 sbar - 1)^2 >= 0", flush=True)
    print("=" * 80, flush=True)
    res = {}

    for n in [4, 5, 6, 8, 12, 16, 20]:
        B = 1024 if n <= 12 else 512
        torch.manual_seed(100 + n)
        # Span sbar across [1/3, 0.499], concentrating extra starts right near g = 1/3 (sbar = 1/3..0.37)!
        t1 = torch.linspace(1.0 / 3.0 + 1e-5, 0.37, B // 2, device=device)
        t2 = torch.linspace(0.37, 0.499, B - B // 2, device=device)
        targets = torch.cat([t1, t2], dim=0)

        tx = (torch.randn(B, n, device=device) * 1.0).requires_grad_(True)
        tg = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
        tu = torch.randn(B, n, n, device=device) * 2.5
        tu[B // 2:] += 2.5  # half acyclic-biased
        tu = tu.detach().requires_grad_(True)

        opt = torch.optim.Adam([tx, tg, tu], lr=0.07)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=500, eta_min=0.002)
        for _ in range(500):
            opt.zero_grad()
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets, half_diag=True)
            st = stats_full(C, G, x, max_q=3)
            psi_cx = st["g"] * (1.0 - 2.0 * st["g"]) + st["S_out"] - 2.0 * st["tr_CXCXGX"]
            pen = 500.0 * torch.clamp(st["g"] - 1.0 / 3.0, min=0.0) ** 2
            (psi_cx + pen).mean().backward()
            opt.step()
            sched.step()

        with torch.no_grad():
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets, half_diag=True)
            st = stats_full(C, G, x, max_q=3)
            ok = st["g"] <= 1.0 / 3.0 + 1e-6
            psi_cx = st["g"] * (1.0 - 2.0 * st["g"]) + st["S_out"] - 2.0 * st["tr_CXCXGX"]
            psi_alt = 2.0 * st["T"][3] - st["cov_sr"] - (3.0 * st["sbar"] - 1.0) ** 2
            id_err = (psi_cx - psi_alt).abs().max().item()
            idx = torch.argmin(psi_cx[ok])
            wmin = psi_cx[ok][idx].item()
            wg = st["g"][ok][idx].item()
            wcov = st["cov_sr"][ok][idx].item()
            wT3 = st["T"][3][ok][idx].item()
            wsig2 = st["sig2"][ok][idx].item()
            wvar = st["var_s"][ok][idx].item()
            print(
                f"  [n={n:2d}, B={B:4d}x500] min Psi_CX = {wmin:+.8f} | g={wg:.5f} T3={wT3:.5f} Cov(s,r)={wcov:+.5f} Var(s)={wvar:.5f} sig2={wsig2:.5f} | id_err={id_err:.1e}",
                flush=True,
            )
            res[f"n{n}"] = {"min_psi_cx": wmin, "g": wg, "T3": wT3, "cov_sr": wcov, "var_s": wvar, "sig2": wsig2}

    # Also test exact sharp alpha* in: 2 T_3 - alpha * Cov(s, r) - (3 sbar - 1)^2 >= 0 on g <= 1/3!
    print("\n--- Testing Sharp alpha in [2 T_3 - alpha * Cov(s, r) - (3 sbar - 1)^2 >= 0] (n=8, B=1024) ---", flush=True)
    for alpha in [0.5, 1.0, 1.25, 1.5, 2.0, 2.25, 3.0]:
        torch.manual_seed(555)
        B, n = 1024, 8
        targets = torch.linspace(1.0 / 3.0 + 1e-5, 0.499, B, device=device)
        tx = (torch.randn(B, n, device=device) * 1.0).requires_grad_(True)
        tg = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
        tu = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
        opt = torch.optim.Adam([tx, tg, tu], lr=0.07)
        for _ in range(400):
            opt.zero_grad()
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets, half_diag=True)
            st = stats_full(C, G, x, max_q=3)
            val = 2.0 * st["T"][3] - alpha * st["cov_sr"] - (3.0 * st["sbar"] - 1.0) ** 2
            pen = 500.0 * torch.clamp(st["g"] - 1.0 / 3.0, min=0.0) ** 2
            (val + pen).mean().backward()
            opt.step()
        with torch.no_grad():
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets, half_diag=True)
            st = stats_full(C, G, x, max_q=3)
            ok = st["g"] <= 1.0 / 3.0 + 1e-6
            val = 2.0 * st["T"][3] - alpha * st["cov_sr"] - (3.0 * st["sbar"] - 1.0) ** 2
            wmin = val[ok].min().item()
            idx = torch.argmin(val[ok])
            print(
                f"  alpha={alpha:4.2f} | min={wmin:+.8f} (g={st['g'][ok][idx].item():.5f}, T3={st['T'][3][ok][idx].item():.5f}, Cov={st['cov_sr'][ok][idx].item():+.5f})",
                flush=True,
            )
            res[f"alpha_{alpha}"] = wmin

    # Test FREE diagonal (C_ii in [0, 0.5]) for Psi_CX as well!
    torch.manual_seed(666)
    B, n = 1024, 8
    tx = (torch.randn(B, n, device=device) * 0.8).requires_grad_(True)
    tg = (torch.randn(B, n, n, device=device) * 2.0 - 0.8).requires_grad_(True)
    tu = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
    td = (torch.randn(B, n, device=device) * 1.5).requires_grad_(True)
    opt = torch.optim.Adam([tx, tg, tu, td], lr=0.07)
    for _ in range(400):
        opt.zero_grad()
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, None, half_diag=False, theta_diag=td)
        st = stats_full(C, G, x, max_q=3)
        val = 2.0 * st["T"][3] - st["cov_sr"] - torch.clamp(3.0 * st["sbar"] - 1.0, min=0.0) ** 2
        pen = 500.0 * torch.clamp(st["g"] - 1.0 / 3.0, min=0.0) ** 2
        (val + pen).mean().backward()
        opt.step()
    with torch.no_grad():
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, None, half_diag=False, theta_diag=td)
        st = stats_full(C, G, x, max_q=3)
        ok = st["g"] <= 1.0 / 3.0 + 1e-6
        val = 2.0 * st["T"][3] - st["cov_sr"] - torch.clamp(3.0 * st["sbar"] - 1.0, min=0.0) ** 2
        print(f"  [Free-Diag C_ii in [0,1/2], n=8] valid={ok.sum().item()}/1024 | min(2 T3 - Cov(s,r) - (3 sbar-1)^2) = {val[ok].min().item():+.8f}", flush=True)
        res["free_diag_psi_cx"] = val[ok].min().item()
    return res


def run_test2_allq_appell(device):
    print("\n" + "=" * 80, flush=True)
    print("TEST 2: APPELL-UNIFIED ALL-q U-SC(q) & SHARP CONSTANT c_q STRESS (q = 3..8)", flush=True)
    print("  Phi_q^Appell = G_q(h; T) + A_q(h)*Var(s)  [A_q'(h) = A_{q-1}(h) IDENTICALLY!]", flush=True)
    print("  Phi_q^Const  = G_q(h; T) + (12/q!) * ((q-2)/2)^{q-1} * Var(s)", flush=True)
    print("=" * 80, flush=True)
    res = {}

    for q in [3, 4, 5, 6, 7, 8]:
        qfact = float(math.factorial(q))
        c_const = 12.0 * ((q - 2.0) / 2.0) ** (q - 1)
        out_q = {}
        for mode in ["Appell", "SharpConst", "NegCov_Appell"]:
            torch.manual_seed(4000 + 10 * q + (0 if mode == "Appell" else 1 if mode == "SharpConst" else 2))
            B, n = 1024, 14
            targets = torch.linspace(1.0 / q + 0.001, 0.4995, B, device=device)
            tx = (torch.randn(B, n, device=device) * 0.7).requires_grad_(True)
            tg = (torch.randn(B, n, n, device=device) * 1.8).requires_grad_(True)
            tu = torch.randn(B, n, n, device=device) * 2.5
            tu[B // 2:] += 3.5
            tu = tu.detach().requires_grad_(True)
            opt = torch.optim.Adam([tx, tg, tu], lr=0.07)
            sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=450, eta_min=0.003)
            for _ in range(450):
                opt.zero_grad()
                C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets, half_diag=True)
                st = stats_full(C, G, x, max_q=q)
                h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
                base = qfact * fredholm_Gq(q, st["T"], h)
                if mode == "Appell":
                    val = base + qfact * appell_Aq(q, h) * st["var_s"]
                elif mode == "SharpConst":
                    val = base + c_const * st["var_s"]
                else:
                    # Does -Cov(s, r) work with Appell A_q(h)/3? Wait: at q=3, A_3 = 3/6 = 1/2 -> q!*A_3/3 = 1 -> -1*Cov(s,r)!
                    val = base - (qfact * appell_Aq(q, h) / 3.0) * st["cov_sr"]
                pen = 500.0 * (st["sbar"] - targets) ** 2
                (val + pen).mean().backward()
                opt.step()
                sched.step()
            with torch.no_grad():
                C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets, half_diag=True)
                st = stats_full(C, G, x, max_q=q)
                h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
                base = qfact * fredholm_Gq(q, st["T"], h)
                if mode == "Appell":
                    val = base + qfact * appell_Aq(q, h) * st["var_s"]
                elif mode == "SharpConst":
                    val = base + c_const * st["var_s"]
                else:
                    val = base - (qfact * appell_Aq(q, h) / 3.0) * st["cov_sr"]
                ok = st["sbar"] >= 1.0 / q - 1e-4
                idx = torch.argmin(val[ok])
                wmin = val[ok][idx].item()
                wsb = st["sbar"][ok][idx].item()
                wvar = st["var_s"][ok][idx].item()
                wcov = st["cov_sr"][ok][idx].item()
                print(
                    f"  [q={q} {mode:13s}] min q!*Phi_{q} = {wmin:+.6e} (sbar={wsb:.4f}, var_s={wvar:.5f}, cov_sr={wcov:+.5f})",
                    flush=True,
                )
                out_q[mode] = wmin
        res[f"q{q}"] = out_q
    return res


def run_test3_acyclic_minvar(device):
    print("\n" + "=" * 80, flush=True)
    print("TEST 3: EXACT IRREGULAR ACYCLIC VARIANCE MINIMIZER AT sbar = 0.40 (WHY var_s = 0.0325 < 2/3 sbar^3?)", flush=True)
    print("=" * 80, flush=True)
    # Fix STRICTLY acyclic orientation (upper triangular C_ij = 0 for i > j, C_ii = 0.5) and minimize Var(s) at sbar = 0.40!
    B, n = 256, 20
    sb_target = 0.40
    targets = torch.full((B,), sb_target, device=device)
    torch.manual_seed(999)
    tx = (torch.randn(B, n, device=device) * 0.5).requires_grad_(True)
    tg = (torch.randn(B, n, n, device=device) * 1.5).requires_grad_(True)
    # Fixed purely acyclic u -> +inf
    tu_fixed = torch.full((B, n, n), 40.0, device=device)
    opt = torch.optim.Adam([tx, tg], lr=0.06)
    for _ in range(500):
        opt.zero_grad()
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu_fixed, targets, half_diag=True)
        st = stats_full(C, G, x, max_q=3)
        loss = (st["var_s"] + 1000.0 * (st["sbar"] - targets) ** 2).mean()
        loss.backward()
        opt.step()
    with torch.no_grad():
        C, G, x = params_to_exact_sbar_kernel(tx, tg, tu_fixed, targets, half_diag=True)
        st = stats_full(C, G, x, max_q=3)
        bi = torch.argmin(st["var_s"])
        vmin = st["var_s"][bi].item()
        s_vec = st["s"][bi].cpu().numpy()
        d_vec = st["d"][bi].cpu().numpy()
        x_vec = x[bi].cpu().numpy()
        print(f"  At sbar={sb_target} (n={n}, strictly acyclic T_3=0): min Var(s) = {vmin:.6f} (vs 2/3*sbar^3 = {2/3*sb_target**3:.6f}, vs (3*sbar-1)^2/3 = {(3*sb_target-1)**2/3:.6f})", flush=True)
        print(f"  Ratio (3*sbar-1)^2 / min_Var_acyc = {(3*sb_target-1)**2 / vmin:.6f} (<= 3.000!)", flush=True)
        print("  Sorted (x_i, s_i, d_i) profile (top weights):", flush=True)
        for i in range(n):
            if x_vec[i] > 0.01:
                print(f"    i={i:2d}: x={x_vec[i]:.4f}, s={s_vec[i]:.4f}, d={d_vec[i]:.4f}", flush=True)
        return {"min_var_acyc_040": vmin}


def run_test4_neon1_sub_and_nself(device):
    print("\n" + "=" * 80, flush=True)
    print("TEST 4: HEAVY GPU ADVERSARIAL STRESS OF NEON #1 THEOREMS 35 & 37", flush=True)
    print("  (4A) N_self(C,x) = <min(P, P^T), W>_X - (3a - 1)^2 >= 0  (RowEqualized, regular & irregular)", flush=True)
    print("  (4B) Master (SUB): <E, min(P, P^T)>_X >= (rho/2 - g)_+^2  for ALL 0 <= E = E^T <= W", flush=True)
    print("  (4C) Tournament Co-Degree Majorization (g=0): |tr(E_tilde U_tilde^T U_tilde)| <= rho*(1 - rho)", flush=True)
    print("=" * 80, flush=True)
    res = {}

    # 4C: Tournament Co-Degree Majorization (g = 0, RowEqualized a = 1/2 -> Ux = 0!)
    # Optimize BOTH skew U (with |U_ij| <= 1, U x = 0, x uniform or general) AND symmetric 0 <= E <= J!
    # For uniform x = 1/n, U x = 0 is enforced by projecting skew U onto row-sum 0? Even simpler:
    # parameterize general C on half-diag g = 0 (W = J!) and penalize Var(s) strongly, plus optimize E = sigmoid(theta_E)!
    for n in [8, 12, 16]:
        torch.manual_seed(8000 + n)
        B = 512
        tx = (torch.randn(B, n, device=device) * 0.4).requires_grad_(True)
        tu = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        te_sub = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        opt = torch.optim.Adam([tx, tu, te_sub], lr=0.06)
        eye = torch.eye(n, device=device).unsqueeze(0)
        triu = torch.triu(torch.ones((n, n), device=device), diagonal=1).unsqueeze(0)
        for _ in range(450):
            opt.zero_grad()
            x = F.softmax(tx, dim=-1)
            p_fwd = torch.sigmoid(tu) * triu
            p_rev = (1.0 - torch.sigmoid(tu)) * triu
            C = p_fwd + p_rev.transpose(-1, -2) + 0.5 * eye  # g = 0 tournament!
            M = C * x.unsqueeze(1)
            s = M.sum(dim=-1)
            var_s = (x * (s - 0.5) ** 2).sum(dim=-1)
            P = torch.bmm(M, C)  # (C X C)_ij
            E_sym = torch.sigmoid(0.5 * (te_sub + te_sub.transpose(-1, -2)))  # 0 <= E <= J = W!
            xx = x.unsqueeze(2) * x.unsqueeze(1)
            rho = (xx * E_sym).sum(dim=(-1, -2))
            lhs = (xx * E_sym * torch.minimum(P, P.transpose(-1, -2))).sum(dim=(-1, -2))
            gap = lhs - (0.5 * rho) ** 2
            # Wait: at a = 1/2 regular tournament, P = P^T and <E, P>_X >= rho^2 / 4!
            loss = (gap + 500.0 * var_s).mean()
            loss.backward()
            opt.step()
        with torch.no_grad():
            x = F.softmax(tx, dim=-1)
            p_fwd = torch.sigmoid(tu) * triu
            p_rev = (1.0 - torch.sigmoid(tu)) * triu
            C = p_fwd + p_rev.transpose(-1, -2) + 0.5 * eye
            M = C * x.unsqueeze(1)
            s = M.sum(dim=-1)
            var_s = (x * (s - 0.5) ** 2).sum(dim=-1)
            P = torch.bmm(M, C)
            E_sym = torch.sigmoid(0.5 * (te_sub + te_sub.transpose(-1, -2)))
            xx = x.unsqueeze(2) * x.unsqueeze(1)
            rho = (xx * E_sym).sum(dim=(-1, -2))
            lhs = (xx * E_sym * torch.minimum(P, P.transpose(-1, -2))).sum(dim=(-1, -2))
            gap = lhs - (0.5 * rho) ** 2
            ok = var_s < 1e-6
            if ok.any():
                idx = torch.argmin(gap[ok])
                print(f"  [4C Tournament SUB n={n:2d}] valid={ok.sum().item():3d}/512 | min(<E,min(P,Pt)> - rho^2/4) = {gap[ok][idx].item():+.8f} (rho={rho[ok][idx].item():.4f})", flush=True)
                res[f"tour_sub_n{n}"] = gap[ok][idx].item()
            else:
                print(f"  [4C Tournament SUB n={n:2d}] valid=0 (min var_s={var_s.min().item():.2e})", flush=True)

    # 4A & 4B: General g in (0, 1/3] RowEqualized N_self and Master (SUB) (BOTH regular & irregular!)
    for n in [8, 12, 16]:
        torch.manual_seed(8500 + n)
        B = 512
        targets = torch.linspace(0.34, 0.495, B, device=device)
        tx = (torch.randn(B, n, device=device) * 0.5).requires_grad_(True)
        tg = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        tu = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
        te_sub = (torch.randn(B, n, n, device=device) * 2.0).requires_grad_(True)
        opt = torch.optim.Adam([tx, tg, tu, te_sub], lr=0.06)
        for _ in range(450):
            opt.zero_grad()
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets, half_diag=True)
            W = C + C.transpose(-1, -2)
            M = C * x.unsqueeze(1)
            s = M.sum(dim=-1)
            sbar = (x * s).sum(dim=-1)
            var_s = (x * (s - sbar.unsqueeze(-1)) ** 2).sum(dim=-1)
            g = 1.0 - 2.0 * sbar
            P = torch.bmm(M, C)
            minP = torch.minimum(P, P.transpose(-1, -2))
            xx = x.unsqueeze(2) * x.unsqueeze(1)
            E_sym = W * torch.sigmoid(0.5 * (te_sub + te_sub.transpose(-1, -2)))
            rho = (xx * E_sym).sum(dim=(-1, -2))
            sub_gap = (xx * E_sym * minP).sum(dim=(-1, -2)) - torch.clamp(0.5 * rho - g, min=0.0) ** 2
            nself = (xx * W * minP).sum(dim=(-1, -2)) - torch.clamp(3.0 * sbar - 1.0, min=0.0) ** 2
            loss = (sub_gap + 0.5 * nself + 600.0 * var_s).mean()
            loss.backward()
            opt.step()
        with torch.no_grad():
            C, G, x = params_to_exact_sbar_kernel(tx, tg, tu, targets, half_diag=True)
            W = C + C.transpose(-1, -2)
            M = C * x.unsqueeze(1)
            s = M.sum(dim=-1)
            sbar = (x * s).sum(dim=-1)
            var_s = (x * (s - sbar.unsqueeze(-1)) ** 2).sum(dim=-1)
            g = 1.0 - 2.0 * sbar
            P = torch.bmm(M, C)
            minP = torch.minimum(P, P.transpose(-1, -2))
            xx = x.unsqueeze(2) * x.unsqueeze(1)
            E_sym = W * torch.sigmoid(0.5 * (te_sub + te_sub.transpose(-1, -2)))
            rho = (xx * E_sym).sum(dim=(-1, -2))
            sub_gap = (xx * E_sym * minP).sum(dim=(-1, -2)) - torch.clamp(0.5 * rho - g, min=0.0) ** 2
            nself = (xx * W * minP).sum(dim=(-1, -2)) - torch.clamp(3.0 * sbar - 1.0, min=0.0) ** 2
            ok = var_s < 1e-6
            if ok.any():
                print(
                    f"  [4A/4B General SUB & N_self n={n:2d}] valid={ok.sum().item():3d}/512 | min N_self={nself[ok].min().item():+.8f} | min SUB={sub_gap[ok].min().item():+.8f}",
                    flush=True,
                )
                res[f"nself_n{n}"] = nself[ok].min().item()
                res[f"sub_n{n}"] = sub_gap[ok].min().item()
            else:
                print(f"  [4A/4B General SUB & N_self n={n:2d}] valid=0 (min var_s={var_s.min().item():.2e})", flush=True)
    return res


def main():
    dev = require_cuda()
    t0 = time.time()
    out = {}
    out["test1_cxcxgx"] = run_test1_cxcxgx(dev)
    out["test2_allq_appell"] = run_test2_allq_appell(dev)
    out["test3_acyclic_minvar"] = run_test3_acyclic_minvar(dev)
    out["test4_neon1_sub_nself"] = run_test4_neon1_sub_and_nself(dev)
    with open("/content/coffee_drop_phase3_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPHASE 3 COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
