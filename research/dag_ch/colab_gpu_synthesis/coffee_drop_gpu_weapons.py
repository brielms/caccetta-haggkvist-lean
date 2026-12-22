#!/usr/bin/env python3
"""
Coffee-Drop GPU Proof-Weapon Synthesizer (FP64 PyTorch on Colab GPU).

Runs THREE non-Zeno, proof-weapon discovery experiments (NOT brute-force verification):
  Weapon 1: Exact Global Matrix / Hadamard-SOS & Resolvent-Operator Discovery for Phi_3 and D.
  Weapon 2: Global Monotone Flow / Lyapunov Vector-Field & Directed Zykov Collapse Discovery.
  Weapon 3: Exact Unequalized All-q Moment Corrections Phi_q (q = 3, 4, 5, 6, 7) & Appell Law.

All computations run in float64 on CUDA GPU (strictly requires CUDA; does not silently run CPU).
"""
import json
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np
import torch
import torch.nn.functional as F

torch.set_default_dtype(torch.float64)


def best_rat(val, max_den=240):
    f = Fraction(float(val)).limit_denominator(max_den)
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else f"{f.numerator}"


def require_cuda():
    if not torch.cuda.is_available():
        print("FATAL: CUDA GPU is required (no CPU fallback).", flush=True)
        sys.exit(2)
    dev = torch.device("cuda")
    name = torch.cuda.get_device_name(0)
    mem_gb = torch.cuda.get_device_properties(0).total_memory / (1024 ** 3)
    print(f"[GPU] Device: {name} ({mem_gb:.1f} GB VRAM), PyTorch {torch.__version__}, FP64 enabled", flush=True)
    return dev


# ============================================================================
# Shared Exact SoftKernel Algebra (Batched FP64)
# ============================================================================

def params_to_soft_kernel(theta_x, theta_e, half_diag=True):
    """
    theta_x: [B, n]
    theta_e: [B, n, n, 3]  -> upper triangle i < j gives softmax -> (C_ij, C_ji, G_ij)
    Returns C, G, W, U, x of shapes [B, n, n] and [B, n].
    """
    B, n = theta_x.shape
    device = theta_x.device
    x = F.softmax(theta_x, dim=-1)  # [B, n]
    probs = F.softmax(theta_e, dim=-1)  # [B, n, n, 3]
    triu = torch.triu(torch.ones((n, n), device=device, dtype=torch.bool), diagonal=1)
    p_fwd = probs[..., 0] * triu
    p_rev = probs[..., 1] * triu
    p_gap = probs[..., 2] * triu
    C = p_fwd + p_rev.transpose(-1, -2)
    if half_diag:
        eye = torch.eye(n, device=device).unsqueeze(0)
        C = C + 0.5 * eye
    G = p_gap + p_gap.transpose(-1, -2)
    W = C + C.transpose(-1, -2)  # W_ii = 1 if half_diag, offdiag = 1 - G_ij
    U = C - C.transpose(-1, -2)
    return C, G, W, U, x


def traces_and_stats(C, G, x, max_q=7):
    """
    Exact batched traces T_k = tr((C X)^k) for k=1..max_q and exact score/gap statistics.
    """
    B, n, _ = C.shape
    M = C * x.unsqueeze(1)  # M_ij = C_ij * x_j = (C X)_ij
    s = M.sum(dim=-1)       # s_i = (C x)_i
    r = (C.transpose(-1, -2) * x.unsqueeze(1)).sum(dim=-1)  # r_i = (C^T x)_i
    d = (G * x.unsqueeze(1)).sum(dim=-1)                    # d_i = (G x)_i
    sbar = (x * s).sum(dim=-1)                              # sum x_i s_i
    g = (x * d).sum(dim=-1)                                 # sum x_i d_i = 1 - 2 sbar (for half-diag)
    var_s = (x * (s - sbar.unsqueeze(-1)) ** 2).sum(dim=-1)
    var_r = (x * (r - sbar.unsqueeze(-1)) ** 2).sum(dim=-1)
    sig2 = (x * (d - g.unsqueeze(-1)) ** 2).sum(dim=-1)

    T = {}
    Mk = M
    T[1] = torch.diagonal(Mk, dim1=-2, dim2=-1).sum(dim=-1)
    for k in range(2, max_q + 1):
        Mk = torch.bmm(Mk, M)
        T[k] = torch.diagonal(Mk, dim1=-2, dim2=-1).sum(dim=-1)

    # Exact Hodge quantities: S_out, S_in, Z
    # S_out = sum_{u,v,w} x_u x_v x_w G_vw C_uv C_uw = sum_{u,w} x_u M_uw (M @ G)_uw
    GX = G * x.unsqueeze(1)
    S_out = (x * (M * torch.bmm(M, G)).sum(dim=-1)).sum(dim=-1)
    Mt = C.transpose(-1, -2) * x.unsqueeze(1)
    S_in = (x * (Mt * torch.bmm(Mt, G)).sum(dim=-1)).sum(dim=-1)
    Z = torch.diagonal(torch.bmm(torch.bmm(GX, GX), GX), dim1=-2, dim2=-1).sum(dim=-1)

    h3 = torch.clamp(3.0 * sbar - 1.0, min=0.0)
    phi3 = 2.0 * T[3] + 3.0 * var_s - h3 ** 2
    a_min = s.min(dim=-1).values
    D3_min = 2.0 * T[3] - torch.clamp(3.0 * a_min - 1.0, min=0.0) ** 2

    return {
        "M": M, "GX": GX, "s": s, "r": r, "d": d, "sbar": sbar, "g": g,
        "var_s": var_s, "var_r": var_r, "sig2": sig2,
        "T": T, "S_out": S_out, "S_in": S_in, "Z": Z,
        "phi3": phi3, "D3_min": D3_min, "a_min": a_min,
    }


def fredholm_Gq(q, T, h):
    """Exact G_q(h; T) = sum_{j=3}^q (h^{q-j}/(q-j)!) * (T_j / j) - h^{q-1} / q!"""
    val = -(h ** (q - 1)) / math.factorial(q)
    for j in range(3, q + 1):
        val = val + (h ** (q - j)) / math.factorial(q - j) * (T[j] / float(j))
    return val


# ============================================================================
# Hard Exact Benchmark Kernels (for sanity & tightness checks)
# ============================================================================

def build_benchmark_kernels(device):
    """Build key exact tight & adversarial kernels as list of (name, C, G, x)."""
    benches = []

    def add_binary(name, A, x=None):
        n = A.shape[0]
        A = np.asarray(A, dtype=np.float64)
        np.fill_diagonal(A, 0.0)
        C = A + 0.5 * np.eye(n)
        G = np.ones((n, n)) - np.eye(n) - A - A.T
        assert np.all(G >= -1e-12), f"digon in {name}"
        G = np.clip(G, 0.0, 1.0)
        if x is None:
            x = np.ones(n) / n
        else:
            x = np.asarray(x, dtype=np.float64)
            x = x / x.sum()
        benches.append((
            name,
            torch.tensor(C, device=device).unsqueeze(0),
            torch.tensor(G, device=device).unsqueeze(0),
            torch.tensor(x, device=device).unsqueeze(0),
        ))

    def circulant(n, S):
        A = np.zeros((n, n))
        for i in range(n):
            for s in S:
                A[i, (i + s) % n] = 1.0
        return A

    def lex_prod(A_out, A_in):
        n1, n2 = A_out.shape[0], A_in.shape[0]
        return np.kron(A_out, np.ones((n2, n2))) + np.kron(np.eye(n1), A_in)

    C4 = circulant(4, [1])
    C7_2 = circulant(7, [1, 2])
    C9_2 = circulant(9, [1, 2, 3])
    add_binary("C4", C4)
    add_binary("C7_12", C7_2)
    add_binary("C16=C4[C4]", lex_prod(C4, C4))
    add_binary("C28=C4[C7_12]", lex_prod(C4, C7_2))
    add_binary("C28=C7_12[C4]", lex_prod(C7_2, C4))
    add_binary("C36=C4[C9_123]", lex_prod(C4, C9_2))

    # K_r + dust at g = 1/3 (exact Phi_3 = 0? Wait: on K_r + dust with G=K_r, p=1/sqrt(3) -> D_sym=0)
    # Build 5-vertex Psi-barrier from Neon #2 Round 2: C4 on {0..3} mass p/4 + gap-hub 4 mass 1-p
    p = (12.0 + 2.0 * math.sqrt(15.0)) / 21.0
    A5 = np.zeros((5, 5))
    for i in range(4):
        A5[i, (i + 1) % 4] = 1.0
    x5 = np.array([p / 4, p / 4, p / 4, p / 4, 1.0 - p])
    add_binary("PsiBarrier5v", A5, x5)

    # K4 + 1 dust vertex with exact p = 1/sqrt(3) (gap clique on {0,1,2,3}?)
    # Build continuous K_inf + dust approximation: 6-vertex gap clique + 1 dust vertex
    n_cl = 6
    A_kd = np.zeros((n_cl + 1, n_cl + 1))
    # All edges between clique and dust oriented dust -> clique (or clique -> dust)
    for i in range(n_cl):
        A_kd[n_cl, i] = 1.0
    # g = p^2 * (n_cl-1)/n_cl = 1/3 -> p = sqrt(n_cl / (3*(n_cl-1)))
    p_kd = math.sqrt(n_cl / (3.0 * (n_cl - 1.0)))
    x_kd = np.array([p_kd / n_cl] * n_cl + [1.0 - p_kd])
    add_binary("GapK6_Dust", A_kd, x_kd)

    return benches


def verify_hodge_identity_gpu(benches):
    print("\n[Sanity] Checking exact Hodge identity Phi_3 = 3 S_out + 3 sig2 - Z on benchmarks:", flush=True)
    for name, C, G, x in benches:
        st = traces_and_stats(C, G, x, max_q=7)
        hodge = 3.0 * st["S_out"] + 3.0 * st["sig2"] - st["Z"]
        err = (st["phi3"] - hodge).abs().item() if st["g"].item() <= 1.0 / 3.0 + 1e-12 else 0.0
        g_val = st["g"].item()
        phi_val = st["phi3"].item()
        g4 = 24.0 * fredholm_Gq(4, st["T"], torch.clamp(4.0 * st["sbar"] - 1.0, min=0.0)).item()
        print(f"  {name:16s} | g={g_val:.6f} | Phi3={phi_val:+.8f} | err={err:.1e} | 24*G4={g4:+.8f}", flush=True)


# ============================================================================
# WEAPON 1: Exact Global Matrix / Hadamard-SOS & Resolvent-Operator Discovery
# ============================================================================

def build_degree1_matrix_features(C, G, x):
    """
    Build a rich, n-independent, equivariant basis of degree-1-in-X matrices B_ij(C, G, x)
    [B, F_dim, n, n], all O(1) scale and invariant under vertex relabeling / blow-ups!
    """
    B, n, _ = C.shape
    X = x.unsqueeze(1)  # [B, 1, n]
    Ct = C.transpose(-1, -2)
    W = C + Ct
    U = C - Ct
    M = C * X
    Mt = Ct * X
    GX = G * X
    WX = W * X
    UX = U * X

    s = M.sum(dim=-1)   # [B, n]
    r = Mt.sum(dim=-1)  # [B, n]
    d = GX.sum(dim=-1)  # [B, n]
    g = (x * d).sum(dim=-1, keepdim=True)  # [B, 1]
    ones = torch.ones((B, n, n), device=C.device)

    si = s.unsqueeze(-1).expand(B, n, n)
    sj = s.unsqueeze(-2).expand(B, n, n)
    ri = r.unsqueeze(-1).expand(B, n, n)
    rj = r.unsqueeze(-2).expand(B, n, n)
    di = d.unsqueeze(-1).expand(B, n, n)
    dj = d.unsqueeze(-2).expand(B, n, n)
    gg = g.unsqueeze(-1).expand(B, n, n)

    # All 2-step matrix products (exact degree 1 in X!)
    CC = torch.bmm(M, C)      # (C X C)_ij
    CCt = torch.bmm(M, Ct)    # (C X C^T)_ij
    CtC = torch.bmm(Mt, C)    # (C^T X C)_ij
    CtCt = torch.bmm(Mt, Ct)  # (C^T X C^T)_ij
    CG = torch.bmm(M, G)      # (C X G)_ij
    GC = torch.bmm(GX, C)     # (G X C)_ij
    CtG = torch.bmm(Mt, G)    # (C^T X G)_ij
    GCt = torch.bmm(GX, Ct)   # (G X C^T)_ij
    GG = torch.bmm(GX, G)     # (G X G)_ij

    names = [
        "1", "g", "d_i", "d_j", "s_i", "s_j", "r_i", "r_j",
        "CXC", "CXCt", "CtXC", "CtXCt", "CXG", "GXC", "CtXG", "GXCt", "GXG",
    ]
    feats = torch.stack([
        ones, gg, di, dj, si, sj, ri, rj,
        CC, CCt, CtC, CtCt, CG, GC, CtG, GCt, GG,
    ], dim=1)  # [B, 17, n, n]
    return names, feats


def run_weapon1(device, benches):
    print("\n" + "=" * 80, flush=True)
    print("WEAPON 1: GLOBAL MATRIX HADAMARD-SOS & RESOLVENT-OPERATOR SYNTHESIZER", flush=True)
    print("=" * 80, flush=True)
    t0 = time.time()

    # ------------------------------------------------------------------
    # Part 1A: Exact Polynomial Identity Check!
    # Can Phi_3(C, x) = 3 S_out + 3 sig2 - Z (or (1 - 3g)*... + Phi_3) be written
    # IDENTICALLY as a Global Matrix Hadamard-SOS + (1-3g)*Nonneg?
    # Check BOTH exact linear span (can ANY quadratic form in the 17 degree-1
    # features weighted by {J, C, G, W} reproduce Phi_3 = 3 S_out + 3 sig2 - Z?)
    # AND PSD Gram matrix optimization!
    # ------------------------------------------------------------------
    print("\n--- Part 1A: Testing Exact Global Degree-4 Matrix-Hadamard SOS for Phi_3 ---", flush=True)
    # Generate diverse exact SoftKernels (including g <= 1/3 and general g)
    torch.manual_seed(42)
    B_train = 1024
    n_train = 10
    # Mix of sharp (near-0/1) and continuous soft kernels + biased toward g <= 1/3
    tx = torch.randn(B_train, n_train, device=device) * 0.7
    te = torch.randn(B_train, n_train, n_train, 3, device=device) * 2.5
    te[..., 2] -= 1.2  # favor lower gap density g <= 1/3
    C_tr, G_tr, W_tr, U_tr, x_tr = params_to_soft_kernel(tx, te, half_diag=True)
    st_tr = traces_and_stats(C_tr, G_tr, x_tr, max_q=3)
    # Filter to g <= 1/3 (or keep all and track g <= 1/3)
    mask = st_tr["g"] <= 1.0 / 3.0
    print(f"  Generated {B_train} kernels (n={n_train}): {mask.sum().item()} satisfy g <= 1/3, min Phi3 on g<=1/3 = {st_tr['phi3'][mask].min().item():+.6f}", flush=True)

    # Also build a larger adversarial pool of g <= 1/3 kernels near Phi_3 = 0 via fast GPU GD!
    B_adv = 1024
    n_adv = 12
    tx_a = (torch.randn(B_adv, n_adv, device=device) * 0.5).requires_grad_(True)
    te_a = (torch.randn(B_adv, n_adv, n_adv, 3, device=device) * 2.0)
    te_a[..., 2] -= 1.0
    te_a = te_a.detach().requires_grad_(True)
    opt_a = torch.optim.Adam([tx_a, te_a], lr=0.08)
    for step in range(250):
        opt_a.zero_grad()
        Ca, Ga, _, _, xa = params_to_soft_kernel(tx_a, te_a, half_diag=True)
        sta = traces_and_stats(Ca, Ga, xa, max_q=3)
        pen = 50.0 * torch.clamp(sta["g"] - 1.0 / 3.0, min=0.0) ** 2
        loss = (sta["phi3"] + pen).mean()
        loss.backward()
        opt_a.step()
    with torch.no_grad():
        Ca, Ga, Wa, Ua, xa = params_to_soft_kernel(tx_a, te_a, half_diag=True)
        sta = traces_and_stats(Ca, Ga, xa, max_q=3)
        ok = sta["g"] <= 1.0 / 3.0 + 1e-4
        print(f"  Adversarial near-tight pool (n={n_adv}): {ok.sum().item()}/{B_adv} have g<=1/3, min Phi3={sta['phi3'][ok].min().item():+.8f}, median={sta['phi3'][ok].median().item():+.6f}", flush=True)

    # Now test whether Phi_3(C, x) = sum_{M in {C, G, J}} <M, sum_r (F_r)^2>_X + (1-3g)*Q_nonneg + c*T3
    # Fit on C_tr (ALL g, to test exact identity!) AND on ok-adversarial (g <= 1/3)!
    # Parameterize PSD Gram matrices via Cholesky factors L_M of shape [F_dim, R_rank] for M in {C, G, J}
    # plus vector-SOS factor L_v of shape [V_dim, R_v] on [1, g, d_i, s_i, r_i, (GXd)_i, (CXd)_i, (CtXd)_i, (CXs)_i]
    # plus nonnegative scalar coefficients on (1-3g)*[g, g^2, sig2, var_s, S_out, S_in, Z, T3, g*(1-3g)].
    feat_names, feats_tr = build_degree1_matrix_features(C_tr, G_tr, x_tr)
    F_dim = len(feat_names)

    def eval_sos_ansatz(C, G, x, L_C, L_G, L_J, L_C13, L_G13, raw_nonneg):
        B, n, _ = C.shape
        _, Fmat = build_degree1_matrix_features(C, G, x)  # [B, F, n, n]
        xx = x.unsqueeze(2) * x.unsqueeze(1)  # [B, n, n]
        st = traces_and_stats(C, G, x, max_q=3)
        g = st["g"]
        one_m_3g = 1.0 - 3.0 * g  # >= 0 on g <= 1/3

        def quad_term(L, Wmat):
            # L: [F, R], Fmat: [B, F, n, n] -> proj: [B, R, n, n]
            proj = torch.einsum("fr,bfij->brij", L, Fmat)
            sq = (proj ** 2).sum(dim=1)  # [B, n, n]
            return (xx * Wmat * sq).sum(dim=(-1, -2))

        val = (
            quad_term(L_C, C)
            + quad_term(L_G, G)
            + quad_term(L_J, torch.ones_like(C))
            + one_m_3g * (quad_term(L_C13, C) + quad_term(L_G13, G))
        )
        c_nn = F.softplus(raw_nonneg)
        extra = (
            c_nn[0] * st["T"][3]
            + c_nn[1] * st["S_out"]
            + c_nn[2] * st["S_in"]
            + c_nn[3] * st["sig2"]
            + c_nn[4] * st["var_s"]
            + one_m_3g * (
                c_nn[5] * st["Z"]
                + c_nn[6] * g ** 2
                + c_nn[7] * st["sig2"]
                + c_nn[8] * st["S_out"]
                + c_nn[9] * st["S_in"]
                + c_nn[10] * st["T"][3]
            )
        )
        return val + extra, st["phi3"], g

    # Train exact identity match: minimize mean((ansatz - phi3)^2) on ALL 1024 kernels + adversarial pool!
    # Wait: if Phi3(C, x) === ansatz(C, x) IDENTICALLY for ALL SoftKernels (even g > 1/3 for exact identity,
    # where (1-3g)*nonneg is an EXACT algebraic identity valid for ALL g, hence >= 0 whenever g <= 1/3!!),
    # then fitting on ALL kernels (including g > 1/3!) tests whether an EXACT ALGEBRAIC IDENTITY exists!
    R_rank = 6
    L_C = (torch.randn(F_dim, R_rank, device=device) * 0.05).requires_grad_(True)
    L_G = (torch.randn(F_dim, R_rank, device=device) * 0.05).requires_grad_(True)
    L_J = (torch.randn(F_dim, R_rank, device=device) * 0.05).requires_grad_(True)
    L_C13 = (torch.randn(F_dim, R_rank, device=device) * 0.05).requires_grad_(True)
    L_G13 = (torch.randn(F_dim, R_rank, device=device) * 0.05).requires_grad_(True)
    raw_nn = (torch.full((11,), -3.0, device=device)).requires_grad_(True)

    opt = torch.optim.Adam([L_C, L_G, L_J, L_C13, L_G13, raw_nn], lr=0.03)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=1200, eta_min=1e-4)

    best_rmse = 1e9
    for step in range(1200):
        opt.zero_grad()
        v1, p1, _ = eval_sos_ansatz(C_tr, G_tr, x_tr, L_C, L_G, L_J, L_C13, L_G13, raw_nn)
        v2, p2, _ = eval_sos_ansatz(Ca, Ga, xa, L_C, L_G, L_J, L_C13, L_G13, raw_nn)
        diff1 = v1 - p1
        diff2 = v2 - p2
        loss = (diff1 ** 2).mean() + 2.0 * (diff2 ** 2).mean()
        loss.backward()
        opt.step()
        sched.step()
        if (step + 1) % 300 == 0 or step == 0:
            rmse1 = math.sqrt((diff1 ** 2).mean().item())
            rmse2 = math.sqrt((diff2 ** 2).mean().item())
            max_err = max(diff1.abs().max().item(), diff2.abs().max().item())
            print(f"  [1A-Identity step {step+1:4d}] RMSE_rand={rmse1:.3e} RMSE_adv={rmse2:.3e} max_err={max_err:.3e}", flush=True)
            best_rmse = min(best_rmse, rmse1)

    # Check out-of-sample on fresh n=16 kernels + benchmarks!
    with torch.no_grad():
        tx_te = torch.randn(256, 16, device=device) * 0.6
        te_te = torch.randn(256, 16, 16, 3, device=device) * 2.0
        te_te[..., 2] -= 1.0
        C_te, G_te, _, _, x_te = params_to_soft_kernel(tx_te, te_te, half_diag=True)
        v_te, p_te, g_te = eval_sos_ansatz(C_te, G_te, x_te, L_C, L_G, L_J, L_C13, L_G13, raw_nn)
        oos_rmse = math.sqrt(((v_te - p_te) ** 2).mean().item())
        oos_max = (v_te - p_te).abs().max().item()
        print(f"  [1A-OOS n=16] Exact identity fit: RMSE={oos_rmse:.3e}, max_err={oos_max:.3e}", flush=True)
        # Also test ONE-SIDED lower bound check: is v <= phi3 everywhere? (Wait: if v == phi3 exact, err~0!)
        # Now test LOWER-BOUND mode: we want 0 <= v(C, x) <= phi3(C, x) on ALL g <= 1/3?
        # No, that would just shrink v -> 0! Instead, to PROVE phi3 >= 0, we need
        #   phi3(C, x) - v_SOS(C, x) >= 0 is NOT enough; we need phi3(C, x) >= v_exact >= 0
        #   i.e., an EXACT IDENTITY phi3(C, x) = v_SOS(C, x) + R_manifestly_nonneg(C, x)!!
        # Wait: what if the identity needs a DIFFERENT (non-SOS) positive sign, i.e.,
        #   Phi_3(C, x) + sum_k c_k * Q_k(C, x) === v_SOS(C, x) is useless; we need
        #   Phi_3(C, x) === v_SOS(C, x) (with v_SOS >= 0 manifestly)!
        # Check exact residual on benchmarks:
        for bname, bC, bG, bx in benches:
            bv, bp, bg = eval_sos_ansatz(bC, bG, bx, L_C, L_G, L_J, L_C13, L_G13, raw_nn)
            print(f"    bench {bname:16s} | Phi3={bp.item():+.6f} | SOS_fit={bv.item():+.6f} | diff={(bv-bp).item():+.3e}", flush=True)

    # ------------------------------------------------------------------
    # Part 1B: Exact LINEAR-SPAN Test for Degree-4 Matrix-Hadamard Basis!
    # Does Phi_3(C, x) even LIE in the linear span of {xx * M * B_a * B_b} + (1-3g)*{...}
    # (before restricting to PSD)? If YES -> exact SDP/SOS exists; if NO -> we know
    # IMMEDIATELY what missing basis element (e.g., 3-step or resolvent!) is required!
    # ------------------------------------------------------------------
    print("\n--- Part 1B: Exact Linear-Span Diagnostic (Does Phi_3 lie in deg-4 Matrix-Hadamard span?) ---", flush=True)
    with torch.no_grad():
        B_ls = 2048
        n_ls = 8
        tx_ls = torch.randn(B_ls, n_ls, device=device) * 0.7
        te_ls = torch.randn(B_ls, n_ls, n_ls, 3, device=device) * 1.5
        C_ls, G_ls, W_ls, U_ls, x_ls = params_to_soft_kernel(tx_ls, te_ls, half_diag=True)
        st_ls = traces_and_stats(C_ls, G_ls, x_ls, max_q=3)
        _, F_ls = build_degree1_matrix_features(C_ls, G_ls, x_ls)  # [B, 17, n, n]
        xx_ls = x_ls.unsqueeze(2) * x_ls.unsqueeze(1)
        cols = []
        # All pairs (a <= b) weighted by C, G, J -> 3 * 153 = 459 features!
        for Wmat in [C_ls, G_ls, torch.ones_like(C_ls)]:
            # compute [B, F, F] Gram tensor: sum_{i,j} x_i x_j Wmat_ij F_a_ij F_b_ij
            wF = F_ls * (xx_ls * Wmat).unsqueeze(1)  # [B, F, n, n]
            Gtensor = torch.einsum("bfij,bgij->bfg", wF, F_ls)  # [B, F, F]
            idx_a, idx_b = torch.triu_indices(F_dim, F_dim, device=device)
            cols.append(Gtensor[:, idx_a, idx_b])
        # Also include (1 - 3g) * same features for C and G? First test WITHOUT (1-3g), then WITH (1-3g)!
        X_base = torch.cat(cols, dim=1)  # [B, 459]
        y_phi = st_ls["phi3"]            # [B]
        sol = torch.linalg.lstsq(X_base, y_phi.unsqueeze(-1)).solution.squeeze(-1)
        res_base = (X_base @ sol - y_phi).abs().max().item()
        X_with13 = torch.cat([X_base, (1.0 - 3.0 * st_ls["g"]).unsqueeze(-1) * X_base[:, :306]], dim=1)
        sol13 = torch.linalg.lstsq(X_with13, y_phi.unsqueeze(-1)).solution.squeeze(-1)
        res_13 = (X_with13 @ sol13 - y_phi).abs().max().item()
        # Out-of-sample check on n=12
        tx_o = torch.randn(256, 12, device=device) * 0.7
        te_o = torch.randn(256, 12, 12, 3, device=device) * 1.5
        C_o, G_o, _, _, x_o = params_to_soft_kernel(tx_o, te_o, half_diag=True)
        st_o = traces_and_stats(C_o, G_o, x_o, max_q=3)
        _, F_o = build_degree1_matrix_features(C_o, G_o, x_o)
        xx_o = x_o.unsqueeze(2) * x_o.unsqueeze(1)
        cols_o = []
        idx_a, idx_b = torch.triu_indices(F_dim, F_dim, device=device)
        for Wmat in [C_o, G_o, torch.ones_like(C_o)]:
            wF = F_o * (xx_o * Wmat).unsqueeze(1)
            Gtensor = torch.einsum("bfij,bgij->bfg", wF, F_o)
            cols_o.append(Gtensor[:, idx_a, idx_b])
        X_o_base = torch.cat(cols_o, dim=1)
        oos_base = (X_o_base @ sol - st_o["phi3"]).abs().max().item()
        X_o_13 = torch.cat([X_o_base, (1.0 - 3.0 * st_o["g"]).unsqueeze(-1) * X_o_base[:, :306]], dim=1)
        oos_13 = (X_o_13 @ sol13 - st_o["phi3"]).abs().max().item()
        print(f"  Linear span WITHOUT (1-3g): train_max_err={res_base:.3e}, OOS(n=12)_max_err={oos_base:.3e}", flush=True)
        print(f"  Linear span WITH    (1-3g): train_max_err={res_13:.3e}, OOS(n=12)_max_err={oos_13:.3e}", flush=True)

    # ------------------------------------------------------------------
    # Part 1C: Resolvent / hAccretive Spectral & Matrix-Trace Inequality Probe!
    # Using hAccretive: (I + R * X^{1/2} C X^{1/2}) is strictly accretive for R in (0, 3]!
    # Test exact resolvent invariants:
    #   f(R) = log det(I + R M) - (1/a) log(1 + a R)   [where M = C X, a = sbar]
    #   r_k(R) = tr((I + R M)^{-1} M^k)
    #   Re tr((I + R C_tilde)^{-1} A (I + R C_tilde)^{-T} B)
    # Check across 1,024 adversarial near-tight kernels (g <= 1/3, both RowEqualized & unequalized)
    # whether:
    #   (i) Real-axis log-det wall: log det(I + R M) >= (1/a) log(1 + a R) holds for ALL R in (0, 3]
    #       (even unequalized with a = sbar? Or with a = a_min? Or with Var(s) correction?!)
    #   (ii) Direct resolvent trace bound: tr(M^2 (I + R M)^{-1}) vs ideal a^2 / (1 + a R)
    #   (iii) Symmetrized resolvent energy: tr((I + R C_tilde)^{-1} C_tilde^2) vs ...
    # ------------------------------------------------------------------
    print("\n--- Part 1C: Resolvent / hAccretive Real-Axis & Complex-Strip Wall Probe ---", flush=True)
    with torch.no_grad():
        # Evaluate on Ca, Ga, xa (filtered to g <= 1/3) AND on RowEqualized-ish & general kernels!
        C_sub = Ca[ok]
        G_sub = Ga[ok]
        x_sub = xa[ok]
        st_sub = traces_and_stats(C_sub, G_sub, x_sub, max_q=7)
        M_sub = st_sub["M"]  # [B', n, n]
        B_p, n_p, _ = M_sub.shape
        I_p = torch.eye(n_p, device=device).unsqueeze(0)
        sbar = st_sub["sbar"]
        amin = st_sub["a_min"]
        var_s = st_sub["var_s"]

        # Check eigenvalues of M_sub and accretivity of I + 3 C_tilde
        sqx = torch.sqrt(x_sub.clamp(min=1e-15))
        Ctilde = sqx.unsqueeze(2) * C_sub * sqx.unsqueeze(1)
        sym_part = 0.5 * (Ctilde + Ctilde.transpose(-1, -2))
        min_sym_eig = torch.linalg.eigvalsh(sym_part).min(dim=-1).values
        print(f"  On {B_p} adversarial g<=1/3 kernels: min eig((Ctilde+Ctilde^T)/2) = {min_sym_eig.min().item():+.6f} (accretive at R=3 iff > -1/3 = -0.333333)", flush=True)

        # Check log det(I + R M) - (1/sbar) log(1 + sbar*R) and its Var(s) shift for R = 0.5, 1, 2, 3, 4, 6
        for R in [0.5, 1.0, 2.0, 3.0, 4.0, 6.0]:
            A_mat = I_p + R * M_sub
            sign, logabsdet = torch.linalg.slogdet(A_mat)
            # Also check complex eigenvalues to confirm real det > 0
            ideal_sbar = (1.0 / sbar) * torch.log(1.0 + sbar * R)
            ideal_amin = (1.0 / amin.clamp(min=1e-6)) * torch.log(1.0 + amin.clamp(min=1e-6) * R)
            gap_sbar = logabsdet - ideal_sbar
            gap_amin = logabsdet - ideal_amin
            # Compare Taylor-expanded log det:
            # log det(I + R M) = R T1 - R^2/2 T2 + R^3/3 T3 - ...
            # Note T1 = 1/2 (half-diag), while (1/a)log(1+aR) = R - a R^2/2 + a^2 R^3/3 - ...
            # Wait: for half-diag C_ii = 1/2, T1 = 1/2 != 1! For zero-diag C0 = C - 1/2 I, T1 = 0!
            # Recall Fredholm F_M(R) = exp(-R/2 ...)? Let's check BOTH C (half-diag) and C0 = C - 0.5 I!
            C0 = C_sub - 0.5 * I_p
            M0 = C0 * x_sub.unsqueeze(1)
            # Notice: (1 + a R)^{1/a} has log = R - a R^2/2 + a^2 R^3/3 - a^3 R^4/4 + ...
            # Wait: our Capstone Fredholm series is:
            #   sum_{j>=3} (T_j/j) R^j >= ... i.e. -log det(I - R M) - R T_1 - (R^2/2) T_2 !
            # Let's check EXACTLY the real-axis Fredholm inequality from Capstone!
            # Remember: G_q(h; T) = [R^q] e^{h R} * (sum_{j>=3} (T_j/j) R^j) - h^{q-1}/q!
            # WAIT: [R^q] (e^{h R} * (-log det(I - R M) - R T1 - R^2/2 T2)) >= h^{q-1}/q!
            # Let's check -log det(I - R M) - R T1 - R^2/2 T2 vs (e^{-hR} * ...)!
            # Specifically, sum_{q>=3} (h^{q-1}/q!) R^q = (1/h) * (e^{h R} - 1 - h R - (hR)^2/2)!
            # Dividing by e^{h R}:
            #   sum_{j>=3} (T_j/j) R^j  vs  (1/h) * (1 - e^{-h R}(1 + h R + (h R)^2/2))  [for h = 3a-1? No, h depends on q!]
            # Check direct resolvent tr(M^2 (I + R M)^{-1}) (Stieltjes/Herglotz!)
            invA = torch.linalg.inv(A_mat)
            tr_M2_inv = torch.diagonal(torch.bmm(torch.bmm(M_sub, M_sub), invA), dim1=-2, dim2=-1).sum(dim=-1)
            tr_M3_inv = torch.diagonal(torch.bmm(torch.bmm(torch.bmm(M_sub, M_sub), M_sub), invA), dim1=-2, dim2=-1).sum(dim=-1)
            print(f"  R={R:3.1f} | min det>0={(sign>0).all().item()} | min[logdet-(1/amin)log(1+amin*R)]={gap_amin.min().item():+.6f} | min tr(M^2(I+RM)^-1)={tr_M2_inv.min().item():+.6f} | min tr(M^3(I+RM)^-1)={tr_M3_inv.min().item():+.6f}", flush=True)

    # Check exact benchmark values of F(R) = sum_{j>=3} (T_j/j) R^j = -log det(I - R M) - R T_1 - R^2/2 T_2
    # Wait: for M with rho(M) = a (eigenvalue a, since Cx = a 1!), -log det(I - R M) blows up at R = 1/a!
    # So for R in (0, 1/a), compare -log det(I - R M) - R T_1 - (R^2/2) T_2 against rank-1 (C_ij = a):
    # On rank-1 (all eigenvalues 0 except one = a): T_j = a^j, so sum_{j>=3} a^j R^j / j = -log(1 - a R) - a R - (a R)^2/2.
    # On C4[C4] (a = 3/8 = 0.375): compare!
    print("\n  [1C-Exact] Comparing -log det(I - R M) - R T1 - R^2/2 T2 on C16, C28, PsiBarrier vs rank-1:", flush=True)
    with torch.no_grad():
        for bname, bC, bG, bx in benches[:6]:
            st = traces_and_stats(bC, bG, bx, max_q=3)
            M = st["M"][0]
            n = M.shape[0]
            a = st["sbar"].item()
            T1, T2, T3 = st["T"][1].item(), st["T"][2].item(), st["T"][3].item()
            R = 0.5 / max(a, 0.25)
            sign, ld = torch.linalg.slogdet(torch.eye(n, device=device) - R * M)
            f_val = -ld.item() - R * T1 - 0.5 * R * R * T2
            r1_val = -math.log(1.0 - a * R) - a * R - 0.5 * (a * R) ** 2
            print(f"    {bname:16s} | a={a:.4f} R={R:.3f} | F_M(R)={f_val:+.6f} | rank1={r1_val:+.6f} | 2T3-(3a-1)^2={(2*T3-max(0,3*a-1)**2):+.6f}", flush=True)

    print(f"[Weapon 1 done in {time.time()-t0:.1f}s]", flush=True)
    return {"w1a_oos_rmse": oos_rmse, "w1b_span_base": oos_base, "w1b_span_13": oos_13}


# ============================================================================
# WEAPON 2: Global Monotone Flow / Lyapunov Vector-Field & Zykov Collapse
# ============================================================================

def run_weapon2(device, benches):
    print("\n" + "=" * 80, flush=True)
    print("WEAPON 2: GLOBAL MONOTONE LYAPUNOV FLOW & DIRECTED ZYKOV COLLAPSE DISCOVERY", flush=True)
    print("=" * 80, flush=True)
    t0 = time.time()

    # ------------------------------------------------------------------
    # Part 2A: Exact Directed Zykov Twin-Cloning Test Across 4,096 Kernels!
    # Given ANY SoftKernel (C, G, x) with g <= 1/3, for every pair (u, v) (u != v),
    # define the exact directed Zykov clone u <- v (keeping G_uv unchanged OR setting
    # G_uv = 0 / merging u into v with weight x_u + x_v!).
    # Wait:
    #   Operation Z1 (Merge u into v: strict n -> n-1!): delete u, set x'_v = x_v + x_u!
    #   Operation Z2 (Gap-twin clone u <- v: copy v's row/col to u, set G'_uv = 1, C'_uv = C'_vu = 0)!
    #   Operation Z3 (Symmetric weight shift x -> x + t (e_u - e_v) to boundary x_u = 0 or x_v = 0)!
    # Test on 2,048 random + adversarial g <= 1/3 kernels:
    #   For EVERY kernel, does there ALWAYS exist a pair (u, v) where:
    #     - Z1 (merge u -> v, reducing n by 1!) satisfies g' <= 1/3 AND Phi_3' <= Phi_3?
    #     - Or Z1 weighted average x_u * Phi(u<-v) + x_v * Phi(v<-u) <= (x_u + x_v) * Phi?
    #     - Or Z2 (gap-twin clone) satisfies g' <= 1/3 AND Phi_3' <= Phi_3?
    # ------------------------------------------------------------------
    print("\n--- Part 2A: Testing Exact Directed Zykov Merge (n -> n-1) & Twin-Clone on 1,024 Kernels ---", flush=True)
    torch.manual_seed(123)
    B_z = 512
    n_z = 10
    # Generate near-tight adversarial g <= 1/3 kernels (pure 0/1-ish and continuous)
    tx = (torch.randn(B_z, n_z, device=device) * 0.4).requires_grad_(True)
    te = (torch.randn(B_z, n_z, n_z, 3, device=device) * 2.5)
    te[..., 2] -= 1.0
    te = te.detach().requires_grad_(True)
    opt = torch.optim.Adam([tx, te], lr=0.07)
    for _ in range(180):
        opt.zero_grad()
        Cz, Gz, _, _, xz = params_to_soft_kernel(tx, te, half_diag=True)
        stz = traces_and_stats(Cz, Gz, xz, max_q=3)
        loss = (stz["phi3"] + 40.0 * torch.clamp(stz["g"] - 1.0 / 3.0, min=0.0) ** 2).mean()
        loss.backward()
        opt.step()

    with torch.no_grad():
        Cz, Gz, _, _, xz = params_to_soft_kernel(tx, te, half_diag=True)
        stz = traces_and_stats(Cz, Gz, xz, max_q=3)
        ok = (stz["g"] <= 1.0 / 3.0 + 1e-4) & (stz["phi3"] > 1e-6)
        Cz, Gz, xz = Cz[ok], Gz[ok], xz[ok]
        phi0 = stz["phi3"][ok]
        g0 = stz["g"][ok]
        Bk = Cz.shape[0]
        print(f"  Testing {Bk} near-tight g<=1/3 kernels (n={n_z}, min Phi3={phi0.min().item():+.6f}):", flush=True)

        # Evaluate ALL n*(n-1) merges (delete u, add x_u to x_v) in parallel!
        best_dphi_feas = torch.full((Bk,), 1e9, device=device)
        best_dphi_any = torch.full((Bk,), 1e9, device=device)
        best_dphi_gap = torch.full((Bk,), 1e9, device=device)
        best_dphi_act = torch.full((Bk,), 1e9, device=device)
        # Also evaluate ALL n*(n-1) pure 1-vertex deletions!
        best_del_feas = torch.full((Bk,), 1e9, device=device)
        for u in range(n_z):
            keep = [k for k in range(n_z) if k != u]
            C_del = Cz[:, keep, :][:, :, keep]
            G_del = Gz[:, keep, :][:, :, keep]
            x_del = xz[:, keep]
            x_del = x_del / x_del.sum(dim=-1, keepdim=True)
            st_del = traces_and_stats(C_del, G_del, x_del, max_q=3)
            feas_del = st_del["g"] <= 1.0 / 3.0 + 1e-6
            dphi_del = torch.where(feas_del, st_del["phi3"] - phi0, torch.full_like(phi0, 1e9))
            best_del_feas = torch.minimum(best_del_feas, dphi_del)

            for v_idx, v in enumerate(keep):
                # Merge u into v: keep nodes = keep, x_m[v_idx] += x_u
                x_m = xz[:, keep].clone()
                x_m[:, v_idx] += xz[:, u]
                st_m = traces_and_stats(C_del, G_del, x_m, max_q=3)
                dphi = st_m["phi3"] - phi0
                feas = st_m["g"] <= 1.0 / 3.0 + 1e-6
                best_dphi_any = torch.minimum(best_dphi_any, dphi)
                best_dphi_feas = torch.minimum(best_dphi_feas, torch.where(feas, dphi, torch.full_like(dphi, 1e9)))
                is_gap = Gz[:, u, v] > 0.5
                best_dphi_gap = torch.minimum(best_dphi_gap, torch.where(feas & is_gap, dphi, torch.full_like(dphi, 1e9)))
                best_dphi_act = torch.minimum(best_dphi_act, torch.where(feas & (~is_gap), dphi, torch.full_like(dphi, 1e9)))

        print(f"  [Zykov Merge u->v (n->n-1)] Feasible g'<=1/3 & dPhi<=0 exists on: {(best_dphi_feas <= 1e-9).sum().item()}/{Bk} kernels (max best dPhi = {best_dphi_feas.max().item():+.6f})", flush=True)
        print(f"    - via GAP pair (G_uv>0.5):    {(best_dphi_gap <= 1e-9).sum().item()}/{Bk}", flush=True)
        print(f"    - via ACTIVE pair (G_uv<=0.5):{(best_dphi_act <= 1e-9).sum().item()}/{Bk}", flush=True)
        print(f"  [1-Vertex Deletion (n->n-1)] Feasible g'<=1/3 & dPhi<=0 exists on: {(best_del_feas <= 1e-9).sum().item()}/{Bk} kernels (max best dPhi = {best_del_feas.max().item():+.6f})", flush=True)

        # Also check on EXACT tight benchmarks (C16, C28, PsiBarrier5v, GapK6_Dust)!
        print("  [Zykov Merge on Exact Benchmarks]:", flush=True)
        for bname, bC, bG, bx in benches:
            nb = bC.shape[1]
            st0 = traces_and_stats(bC, bG, bx, max_q=3)
            p0 = st0["phi3"].item()
            bd_feas = 1e9
            bd_gap = 1e9
            for u in range(nb):
                keep = [k for k in range(nb) if k != u]
                Cm = bC[:, keep, :][:, :, keep]
                Gm = bG[:, keep, :][:, :, keep]
                for vi, v in enumerate(keep):
                    xm = bx[:, keep].clone()
                    xm[:, vi] += bx[:, u]
                    stm = traces_and_stats(Cm, Gm, xm, max_q=3)
                    if stm["g"].item() <= 1.0 / 3.0 + 1e-9:
                        dp = stm["phi3"].item() - p0
                        bd_feas = min(bd_feas, dp)
                        if bG[0, u, v].item() > 0.5:
                            bd_gap = min(bd_gap, dp)
            print(f"    {bname:16s} | Phi3={p0:+.6f} | best feas Zykov merge dPhi={bd_feas:+.6f} | best gap-merge={bd_gap:+.6f}", flush=True)

    # ------------------------------------------------------------------
    # Part 2B: Universal Monotone Continuous Flow / Lyapunov Vector-Field Search!
    # Search over equivariant simplex velocity v_i = sum_k a_k f_k(i) (preserving sum x = 1)
    # AND equivariant edge-rotation velocity (preserving C_ij + C_ji + G_ij = 1, i.e. skew-rotation
    # U_dot on fixed G, plus gap-transfer velocity!) such that:
    #   d/dt g <= 0  AND  d/dt Phi_3 <= 0  simultaneously on ALL 1,024 kernels!
    # Wait: compute the EXACT gradient grad_x Phi_3 and grad_x g via autograd, and check
    # whether a simple CLOSED-FORM degree-1/2 equivariant vector field achieves:
    #   <v, grad_x Phi_3> <= 0  AND  <v, grad_x g> <= 0  with strict negativity away from Phi_3 = 0!
    # ------------------------------------------------------------------
    print("\n--- Part 2B: Universal Lyapunov Flow Search (Simplex x-flow + Skew U-flow) ---", flush=True)
    # Build diverse pool of 1,024 g <= 1/3 kernels (mix of random + near-tight)
    B_f = 512
    n_f = 10
    tx_f = torch.randn(B_f, n_f, device=device) * 0.6
    te_f = torch.randn(B_f, n_f, n_f, 3, device=device) * 2.0
    te_f[..., 2] -= 1.2
    with torch.no_grad():
        Cr, Gr, _, _, xr = params_to_soft_kernel(tx_f, te_f, half_diag=True)
        str_ = traces_and_stats(Cr, Gr, xr, max_q=3)
        m_r = str_["g"] <= 1.0 / 3.0
        C_pool = torch.cat([Cr[m_r], Cz[:min(256, Bk)]], dim=0)
        G_pool = torch.cat([Gr[m_r], Gz[:min(256, Bk)]], dim=0)
        x_pool = torch.cat([xr[m_r], xz[:min(256, Bk)]], dim=0)
    Bp = C_pool.shape[0]

    # Precompute exact gradients dPhi3/dx, dg/dx, dPhi3/dU (at fixed G: C = (W+U)/2 -> dPhi3/dU_ij = 0.5*(dPhi3/dC_ij - dPhi3/dC_ji))
    x_var = x_pool.detach().clone().requires_grad_(True)
    W_pool = C_pool + C_pool.transpose(-1, -2)
    U_var = (C_pool - C_pool.transpose(-1, -2)).detach().clone().requires_grad_(True)
    C_from_U = 0.5 * (W_pool + U_var)
    st_p = traces_and_stats(C_from_U, G_pool, x_var, max_q=3)
    grad_phi_x, grad_phi_U = torch.autograd.grad(st_p["phi3"].sum(), [x_var, U_var], retain_graph=True)
    grad_g_x, = torch.autograd.grad(st_p["g"].sum(), [x_var])

    # Check exact feasibility of simultaneous descent on EVERY kernel:
    # For fixed G, U-flow preserves g identically (dg/dU == 0!) and preserves |U_ij| <= W_ij!
    # The steepest feasible U-descent rate is:
    #   rate_U = sum_{i < j} [ grad_phi_U_ij * (-W_ij - U_ij) if grad > 0 else grad_phi_U_ij * (W_ij - U_ij) ] <= 0
    # Wait: even simpler, on any pair (i,j), pushing U_ij toward -W_ij * sgn(grad_phi_U_ij) ALWAYS decreases Phi_3!
    with torch.no_grad():
        triu_p = torch.triu(torch.ones((n_f, n_f), device=device), diagonal=1).unsqueeze(0)
        # Note: grad_phi_U is skew-symmetric since U is skew? Actually C_from_U uses U_ij and U_ji independently,
        # so skew gradient is gU_skew = grad_phi_U - grad_phi_U^T!
        gU_skew = grad_phi_U - grad_phi_U.transpose(-1, -2)
        target_U = -W_pool * torch.sign(gU_skew)
        dPhi_U_opt = (gU_skew * (target_U - U_var) * triu_p).sum(dim=(-1, -2))
        print(f"  Pool size={Bp}: pure skew-flow (fixed G, fixed x) steepest dPhi_U <= 0: frac(dPhi_U < -1e-6) = {(dPhi_U_opt < -1e-6).float().mean().item():.3f}, max={dPhi_U_opt.max().item():+.3e}", flush=True)

        # Now check SIMPLE CLOSED-FORM X-FLOW (preserving sum x = 1, x >= 0):
        # Replicator x_dot_i = x_i * (v_i - sum_j x_j v_j)
        # Vertex features (all degree-1 or degree-2 in X):
        M = C_pool * x_pool.unsqueeze(1)
        Mt = C_pool.transpose(-1, -2) * x_pool.unsqueeze(1)
        GX = G_pool * x_pool.unsqueeze(1)
        d = st_p["d"].detach()
        s = st_p["s"].detach()
        r = st_p["r"].detach()
        g = st_p["g"].detach().unsqueeze(-1)
        # Quadratic vertex invariants:
        d2 = d ** 2
        GXd = torch.bmm(GX, d.unsqueeze(-1)).squeeze(-1)
        CXd = torch.bmm(M, d.unsqueeze(-1)).squeeze(-1)
        CtXd = torch.bmm(Mt, d.unsqueeze(-1)).squeeze(-1)
        CXs = torch.bmm(M, s.unsqueeze(-1)).squeeze(-1)
        # z_k = (G X G X G)_kk, e_G(O(k)) = sum_{v,w} x_v x_w G_vw C_kv C_kw = sum_w M_kw (M @ G)_kw
        z_k = torch.diagonal(torch.bmm(torch.bmm(GX, GX), G_pool), dim1=-2, dim2=-1)
        eO_k = (M * torch.bmm(M, G_pool)).sum(dim=-1)
        eI_k = (Mt * torch.bmm(Mt, G_pool)).sum(dim=-1)
        # m_in_k = sum_w x_w G_kw (C^T X C)_kw? No, sum_w x_w G_kw m_in_kw = (G X (C^T X C))_kk?
        # m_in_kw = sum_u x_u C_uk C_uw = (C^T X C)_kw -> sum_w x_w G_kw m_in_kw = sum_w G_kw x_w (C^T X C)_wk!
        min_kw = torch.bmm(C_pool.transpose(-1, -2) * x_pool.unsqueeze(1), C_pool)
        sum_G_min = (GX * min_kw).sum(dim=-1)
        v_names = ["d", "s", "r", "d^2", "GXd", "CXd", "CtXd", "CXs", "z_k", "eO_k", "eI_k", "sum_G_min", "grad_phi_x"]
        V_feats = torch.stack([d, s, r, d2, GXd, CXd, CtXd, CXs, z_k, eO_k, eI_k, sum_G_min, grad_phi_x], dim=-1)  # [Bp, n, 13]

    # Optimize linear weights w_v on V_feats[:12] (WITHOUT grad_phi_x!) so replicator flow has
    # dPhi/dt < 0 AND dg/dt <= 0 on as close to 100% of kernels as possible!
    w_v = torch.zeros(12, device=device, requires_grad=True)
    opt_w = torch.optim.Adam([w_v], lr=0.05)
    V_no_grad = V_feats[..., :12].detach()
    gpx = grad_phi_x.detach()
    ggx = grad_g_x.detach()
    for step in range(600):
        opt_w.zero_grad()
        v = torch.einsum("bnk,k->bn", V_no_grad, w_v)
        v_bar = (x_pool * v).sum(dim=-1, keepdim=True)
        xdot = x_pool * (v - v_bar)
        dphi = (xdot * gpx).sum(dim=-1)
        dg = (xdot * ggx).sum(dim=-1)
        # Want dphi <= -margin and dg <= 0 while normalizing ||w_v|| = 1
        norm_w = w_v.norm() + 1e-8
        dphi_n = dphi / norm_w
        dg_n = dg / norm_w
        loss = torch.clamp(dphi_n + 1e-4, min=0.0).mean() * 10.0 + torch.clamp(dg_n, min=0.0).mean() * 10.0 + 0.01 * dphi_n.mean()
        loss.backward()
        opt_w.step()

    with torch.no_grad():
        wn = w_v / (w_v.norm() + 1e-12)
        v = torch.einsum("bnk,k->bn", V_no_grad, wn)
        xdot = x_pool * (v - (x_pool * v).sum(dim=-1, keepdim=True))
        dphi = (xdot * gpx).sum(dim=-1)
        dg = (xdot * ggx).sum(dim=-1)
        both_ok = (dphi <= 1e-7) & (dg <= 1e-7)
        print(f"  [Replicator x-flow (no autograd)] dPhi<=0 & dg<=0 simultaneously on {both_ok.sum().item()}/{Bp} ({100*both_ok.float().mean().item():.1f}%), max_dPhi={dphi.max().item():+.4e}, max_dg={dg.max().item():+.4e}", flush=True)
        print("  Top replicator flow weights:", ", ".join(f"{v_names[i]}={wn[i].item():+.3f}" for i in range(12) if abs(wn[i].item()) > 0.1), flush=True)

        # Also test projected steepest-descent x-flow: v = -grad_phi_x + alpha * (-grad_g_x)
        # Check exact fraction where a feasible tangent x-direction with dPhi < 0 AND dg <= 0 exists!
        # Center gpx, ggx in X-inner product:
        gpx_c = gpx - (x_pool * gpx).sum(dim=-1, keepdim=True)
        ggx_c = ggx - (x_pool * ggx).sum(dim=-1, keepdim=True)
        # Project -gpx_c onto {v : <v, ggx_c>_x <= 0}
        ip_pg = (x_pool * gpx_c * ggx_c).sum(dim=-1, keepdim=True)
        n2_g = (x_pool * ggx_c * ggx_c).sum(dim=-1, keepdim=True).clamp(min=1e-15)
        # If ip_pg < 0, then -gpx_c has < -gpx_c, ggx_c >_x = -ip_pg > 0, so subtract projection onto ggx_c!
        coeff = torch.clamp(-ip_pg / n2_g, min=0.0)
        v_proj = -gpx_c - coeff * ggx_c
        dphi_proj = (x_pool * v_proj * gpx_c).sum(dim=-1)
        dg_proj = (x_pool * v_proj * ggx_c).sum(dim=-1)
        print(f"  [Projected gradient x-flow] dPhi < -1e-7 & dg <= 1e-9 on {((dphi_proj < -1e-7) & (dg_proj <= 1e-9)).sum().item()}/{Bp} kernels!", flush=True)

    print(f"[Weapon 2 done in {time.time()-t0:.1f}s]", flush=True)
    return {
        "zykov_merge_frac": (best_dphi_feas <= 1e-9).float().mean().item(),
        "replicator_both_frac": both_ok.float().mean().item(),
    }


# ============================================================================
# WEAPON 3: Exact Unequalized All-q Moment Corrections Phi_q (q = 3, 4, 5, 6, 7)
# ============================================================================

def compute_zero_on_roweq_moments(C, G, x, st):
    """
    Build a clean, exact basis of invariants that VANISH IDENTICALLY on every
    RowEqualized kernel (where s_i = sbar for all i)!
    Notice:
      ds_i = s_i - sbar  (vanishes identically on RowEqualized!)
      s2_i = (C X s)_i - sbar^2  (vanishes on RowEqualized!)
      s3_i = (C X (C X s))_i - sbar^3  (vanishes on RowEqualized!)
      s4_i = (C X s3)_i - sbar^4  (vanishes on RowEqualized!)
      dr_i = r_i - sbar  (NOTE: does NOT vanish on RowEqualized unless col-equalized too!)
    So EVERY invariant built strictly from ds = s - sbar (and s2 = M s - sbar^2, etc.)
    is GUARANTEED == 0 on every RowEqualized kernel -> proving
      q! * G_q(q*sbar - 1; T) + Corr_q(C, x) >= 0  for all SoftKernels with sbar >= 1/q
    IMMEDIATELY implies FredholmBinomialHolds q on EVERY RowEqualized kernel in 3 lines!
    """
    M = st["M"]
    s = st["s"]
    sbar = st["sbar"].unsqueeze(-1)  # [B, 1]
    ds = s - sbar                     # [B, n], exact 0 on RowEqualized!
    Ms = torch.bmm(M, s.unsqueeze(-1)).squeeze(-1)
    M2s = torch.bmm(M, Ms.unsqueeze(-1)).squeeze(-1)
    M3s = torch.bmm(M, M2s.unsqueeze(-1)).squeeze(-1)
    M4s = torch.bmm(M, M3s.unsqueeze(-1)).squeeze(-1)

    M_ds = torch.bmm(M, ds.unsqueeze(-1)).squeeze(-1)       # M (s - sbar)
    M2_ds = torch.bmm(M, M_ds.unsqueeze(-1)).squeeze(-1)    # M^2 (s - sbar)
    M3_ds = torch.bmm(M, M2_ds.unsqueeze(-1)).squeeze(-1)   # M^3 (s - sbar)
    M4_ds = torch.bmm(M, M3_ds.unsqueeze(-1)).squeeze(-1)   # M^4 (s - sbar)

    Mt = C.transpose(-1, -2) * x.unsqueeze(1)
    Mt_ds = torch.bmm(Mt, ds.unsqueeze(-1)).squeeze(-1)     # M^T (s - sbar)
    # Note: E_x[ds * M_ds] = <ds, M ds>_x; E_x[M_ds^2] = ||M ds||_x^2; etc.
    mu2 = (x * ds ** 2).sum(dim=-1)
    mu3 = (x * ds ** 3).sum(dim=-1)
    mu4 = (x * ds ** 4).sum(dim=-1)
    mu5 = (x * ds ** 5).sum(dim=-1)
    mu6 = (x * ds ** 6).sum(dim=-1)

    # Walk-weighted moments (all EXACT 0 when ds == 0!):
    c_ds_Mds = (x * ds * M_ds).sum(dim=-1)
    c_ds_M2ds = (x * ds * M2_ds).sum(dim=-1)
    c_ds_M3ds = (x * ds * M3_ds).sum(dim=-1)
    c_ds_M4ds = (x * ds * M4_ds).sum(dim=-1)
    n_Mds2 = (x * M_ds ** 2).sum(dim=-1)
    n_M2ds2 = (x * M2_ds ** 2).sum(dim=-1)
    c_Mds_M2ds = (x * M_ds * M2_ds).sum(dim=-1)
    c_ds2_Mds = (x * (ds ** 2) * M_ds).sum(dim=-1)
    c_ds2_M2ds = (x * (ds ** 2) * M2_ds).sum(dim=-1)
    c_ds_Mds2 = (x * ds * (M_ds ** 2)).sum(dim=-1)
    c_ds_Mtds = (x * ds * Mt_ds).sum(dim=-1)  # note <ds, M^T ds>_x == <M ds, ds>_x! Let's check exact symmetry:
    # Actually (x * ds * (Mt ds)) = sum x_i ds_i sum_j C_ji x_j ds_j = sum_{i,j} x_i x_j C_ji ds_i ds_j = <ds, M ds>_x!
    # Instead, ||Mt ds||_x^2 is genuinely distinct!
    n_Mtds2 = (x * Mt_ds ** 2).sum(dim=-1)
    c_Mds_Mtds = (x * M_ds * Mt_ds).sum(dim=-1)

    # Diagonal trace-coupled moments: sum_i x_i * (M^k)_ii * ds_i  (Wait: (M^k)_ii is already x_i-weighted!)
    # Wait: scale-invariant diagonal of M^k is (C X)^{k-1} C evaluated at (i, i) = (M^k)_ii / x_i!
    # Let Dk_i = ((C X)^{k-1} C)_ii: then sum_i x_i * Dk_i = T_k!
    # So sum_i x_i * Dk_i * ds_i vanishes identically on RowEqualized and has EXACT degree k+1 in X (same as T_{k+1})!
    C1 = C
    C2 = torch.bmm(M, C)          # (C X C)
    C3 = torch.bmm(M, C2)         # (C X C X C)
    C4 = torch.bmm(M, C3)
    C5 = torch.bmm(M, C4)
    d2_ii = torch.diagonal(C2, dim1=-2, dim2=-1)
    d3_ii = torch.diagonal(C3, dim1=-2, dim2=-1)
    d4_ii = torch.diagonal(C4, dim1=-2, dim2=-1)
    d5_ii = torch.diagonal(C5, dim1=-2, dim2=-1)
    t_d2_ds = (x * d2_ii * ds).sum(dim=-1)   # degree 3 in X! (Wait: d2_ii = (C X C)_ii is deg 1 in X, ds is deg 1 -> deg 3!)
    t_d3_ds = (x * d3_ii * ds).sum(dim=-1)   # degree 4 in X!
    t_d4_ds = (x * d4_ii * ds).sum(dim=-1)   # degree 5 in X!
    t_d5_ds = (x * d5_ii * ds).sum(dim=-1)   # degree 6 in X!
    t_d2_ds2 = (x * d2_ii * ds ** 2).sum(dim=-1)  # deg 4
    t_d3_ds2 = (x * d3_ii * ds ** 2).sum(dim=-1)  # deg 5

    # Also gap-degree coupled: E_x[(d - g) * ds], E_x[(d - g)^2 * ds], E_x[(d - g) * ds^2]
    # Note: (d - g) does NOT vanish on RowEqualized, ONLY ds vanishes! So anything times ds vanishes on RowEqualized!
    dd = st["d"] - st["g"].unsqueeze(-1)
    c_dd_ds = (x * dd * ds).sum(dim=-1)
    c_dd2_ds = (x * (dd ** 2) * ds).sum(dim=-1)
    c_dd_ds2 = (x * dd * (ds ** 2)).sum(dim=-1)
    c_dd_Mds = (x * dd * M_ds).sum(dim=-1)
    c_dd_M2ds = (x * dd * M2_ds).sum(dim=-1)

    return {
        "mu2": mu2, "mu3": mu3, "mu4": mu4, "mu5": mu5, "mu6": mu6,
        "ds_Mds": c_ds_Mds, "ds_M2ds": c_ds_M2ds, "ds_M3ds": c_ds_M3ds, "ds_M4ds": c_ds_M4ds,
        "Mds2": n_Mds2, "M2ds2": n_M2ds2, "Mds_M2ds": c_Mds_M2ds,
        "ds2_Mds": c_ds2_Mds, "ds2_M2ds": c_ds2_M2ds, "ds_Mds2": c_ds_Mds2,
        "Mtds2": n_Mtds2, "Mds_Mtds": c_Mds_Mtds,
        "d2_ds": t_d2_ds, "d3_ds": t_d3_ds, "d4_ds": t_d4_ds, "d5_ds": t_d5_ds,
        "d2_ds2": t_d2_ds2, "d3_ds2": t_d3_ds2,
        "dd_ds": c_dd_ds, "dd2_ds": c_dd2_ds, "dd_ds2": c_dd_ds2,
        "dd_Mds": c_dd_Mds, "dd_M2ds": c_dd_M2ds,
    }


def build_q_basis(q, h, sbar, mom):
    """
    Build exact homogeneous-degree-(q-1) zero-on-RowEqualized basis for q! * G_q(h; T)!
    Note: T_j has degree j in (C, X), h = q*sbar - 1 has degree 1, so q! * G_q has terms of
    total degree q (e.g., T_q) down to h^{q-1}.
    At q = 3: 6 * G_3 = 2 T_3 - h^2, correction = +3 * mu2  (ONLY mu2, coeff = +3!).
    At q = 4: 24 * G_4 = 6 T_4 + 8 h T_3 - h^3.
      Exact Appell integral of (+3 * mu2) / 6 = +1/2 * mu2 is:
        h * (1/2 * mu2) -> scaled by 24: +12 * h * mu2 !
      Plus pure degree-4 (h=0) terms: mu3, ds_Mds, d3_ds, d2_ds, dd_ds, dd_Mds, sbar*mu2, Mds2, Mtds2, ...!
    """
    if q == 3:
        names = ["mu2", "dd_ds", "d2_ds"]
        feats = [mom["mu2"], mom["dd_ds"], mom["d2_ds"]]
    elif q == 4:
        names = [
            "h*mu2", "sbar*mu2", "mu2",
            "mu3", "ds_Mds", "d3_ds", "d2_ds",
            "Mds2", "Mtds2", "Mds_Mtds",
            "dd_ds", "h*dd_ds", "dd_Mds", "dd_ds2",
        ]
        feats = [
            h * mom["mu2"], sbar * mom["mu2"], mom["mu2"],
            mom["mu3"], mom["ds_Mds"], mom["d3_ds"], mom["d2_ds"],
            mom["Mds2"], mom["Mtds2"], mom["Mds_Mtds"],
            mom["dd_ds"], h * mom["dd_ds"], mom["dd_Mds"], mom["dd_ds2"],
        ]
    elif q == 5:
        names = [
            "h^2*mu2", "h*sbar*mu2", "sbar^2*mu2", "h*mu2", "mu2",
            "h*mu3", "sbar*mu3", "mu3", "mu4",
            "h*ds_Mds", "ds_Mds", "ds_M2ds", "Mds2", "Mtds2", "Mds_Mtds",
            "ds2_Mds", "d4_ds", "h*d3_ds", "d3_ds",
            "h^2*dd_ds", "h*dd_ds", "dd_M2ds", "dd_Mds",
        ]
        feats = [
            (h ** 2) * mom["mu2"], h * sbar * mom["mu2"], (sbar ** 2) * mom["mu2"], h * mom["mu2"], mom["mu2"],
            h * mom["mu3"], sbar * mom["mu3"], mom["mu3"], mom["mu4"],
            h * mom["ds_Mds"], mom["ds_Mds"], mom["ds_M2ds"], mom["Mds2"], mom["Mtds2"], mom["Mds_Mtds"],
            mom["ds2_Mds"], mom["d4_ds"], h * mom["d3_ds"], mom["d3_ds"],
            (h ** 2) * mom["dd_ds"], h * mom["dd_ds"], mom["dd_M2ds"], mom["dd_Mds"],
        ]
    elif q == 6:
        names = [
            "h^3*mu2", "h^2*sbar*mu2", "h^2*mu2", "h*mu2", "mu2",
            "h^2*mu3", "h*mu3", "h*mu4", "mu4", "mu5",
            "h^2*ds_Mds", "h*ds_M2ds", "ds_M3ds", "h*Mds2", "h*Mtds2", "M2ds2",
            "d5_ds", "h*d4_ds", "h^2*d3_ds",
            "h^3*dd_ds", "h^2*dd_ds",
        ]
        feats = [
            (h ** 3) * mom["mu2"], (h ** 2) * sbar * mom["mu2"], (h ** 2) * mom["mu2"], h * mom["mu2"], mom["mu2"],
            (h ** 2) * mom["mu3"], h * mom["mu3"], h * mom["mu4"], mom["mu4"], mom["mu5"],
            (h ** 2) * mom["ds_Mds"], h * mom["ds_M2ds"], mom["ds_M3ds"], h * mom["Mds2"], h * mom["Mtds2"], mom["M2ds2"],
            mom["d5_ds"], h * mom["d4_ds"], (h ** 2) * mom["d3_ds"],
            (h ** 3) * mom["dd_ds"], (h ** 2) * mom["dd_ds"],
        ]
    else:  # q == 7
        names = [
            "h^4*mu2", "h^3*sbar*mu2", "h^3*mu2", "h^2*mu2", "mu2",
            "h^3*mu3", "h^2*mu3", "h^2*mu4", "h*mu5", "mu6",
            "h^3*ds_Mds", "h^2*ds_M2ds", "h*ds_M3ds", "ds_M4ds",
            "h^2*Mds2", "h*M2ds2", "h*d5_ds", "h^2*d4_ds", "h^3*d3_ds",
        ]
        feats = [
            (h ** 4) * mom["mu2"], (h ** 3) * sbar * mom["mu2"], (h ** 3) * mom["mu2"], (h ** 2) * mom["mu2"], mom["mu2"],
            (h ** 3) * mom["mu3"], (h ** 2) * mom["mu3"], (h ** 2) * mom["mu4"], h * mom["mu5"], mom["mu6"],
            (h ** 3) * mom["ds_Mds"], (h ** 2) * mom["ds_M2ds"], h * mom["ds_M3ds"], mom["ds_M4ds"],
            (h ** 2) * mom["Mds2"], h * mom["M2ds2"], h * mom["d5_ds"], (h ** 2) * mom["d4_ds"], (h ** 3) * mom["d3_ds"],
        ]
    return names, torch.stack(feats, dim=-1)  # [B, K]


def run_weapon3(device):
    print("\n" + "=" * 80, flush=True)
    print("WEAPON 3: EXACT UNEQUALIZED ALL-q PHI_q (q = 3, 4, 5, 6, 7) & APPELL LAW", flush=True)
    print("=" * 80, flush=True)
    t0 = time.time()
    results = {}

    # First check: DOES pure Appell-integrated + (1/2) * h^{q-3}/(q-3)! * mu2 (or pure mu2 + ds_Mds!)
    # already make G_q >= 0 on unequalized kernels, OR what exact sparse rational terms are needed?
    for q in [3, 4, 5, 6, 7]:
        tq = time.time()
        print(f"\n--- Weapon 3 (q = {q}): Discovering Exact Unequalized Correction for {math.factorial(q)} * G_{q} ---", flush=True)
        torch.manual_seed(1000 + q)
        # Adversarial min-max across mixed sizes (n = 8 and n = 14) simultaneously!
        B_adv = 512
        n_adv = 10 if q <= 5 else 12
        tx = (torch.randn(B_adv, n_adv, device=device) * 0.6).requires_grad_(True)
        te = (torch.randn(B_adv, n_adv, n_adv, 3, device=device) * 2.2)
        # Bias slightly toward sbar >= 1/q
        te[..., 2] -= 0.5
        te = te.detach().requires_grad_(True)

        # First measure raw unequalized violation of q! * G_q(q*sbar - 1; T) with ZERO correction!
        opt_raw = torch.optim.Adam([tx, te], lr=0.07)
        qfact = float(math.factorial(q))
        for _ in range(180):
            opt_raw.zero_grad()
            C, G, _, _, x = params_to_soft_kernel(tx, te, half_diag=True)
            st = traces_and_stats(C, G, x, max_q=q)
            h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
            raw_val = qfact * fredholm_Gq(q, st["T"], h)
            pen = 20.0 * torch.clamp(1.0 / q - st["sbar"], min=0.0) ** 2
            (raw_val + pen).mean().backward()
            opt_raw.step()
        with torch.no_grad():
            C0, G0, _, _, x0 = params_to_soft_kernel(tx, te, half_diag=True)
            st0 = traces_and_stats(C0, G0, x0, max_q=q)
            h0 = torch.clamp(q * st0["sbar"] - 1.0, min=0.0)
            raw_min = (qfact * fredholm_Gq(q, st0["T"], h0))[st0["sbar"] >= 1.0 / q - 1e-4].min().item()
            print(f"  Raw unequalized {int(qfact)}*G_{q}(q*sbar-1) worst violation (no correction): {raw_min:+.6f}", flush=True)

            # Check PURE Appell mu2 prediction: c_appell = q! / (2 * (q-3)!) * h^{q-3} * mu2
            # Wait: at q=3 -> 6/2 = 3 * mu2
            #       at q=4 -> 24/2 = 12 * h * mu2
            #       at q=5 -> 120/4 = 30 * h^2 * mu2
            #       at q=6 -> 720/12 = 60 * h^3 * mu2
            #       at q=7 -> 5040/48 = 105 * h^4 * mu2
            mom0 = compute_zero_on_roweq_moments(C0, G0, x0, st0)
            b_names, _ = build_q_basis(q, h0, st0["sbar"], mom0)
            K = len(b_names)

        # Now run MIN-MAX (adversary minimizes Phi_q, defender optimizes sparse coeffs c with L1 sparsity!)
        c_param = torch.zeros(K, device=device, requires_grad=True)
        # Initialize Appell coefficient c[0] = q! / (2*(q-3)!)
        with torch.no_grad():
            c_param[0] = qfact / (2.0 * math.factorial(q - 3))
        opt_c = torch.optim.Adam([c_param], lr=0.08)
        opt_adv = torch.optim.Adam([tx, te], lr=0.04)

        # Re-randomize half the batch to avoid getting stuck in a single corner
        with torch.no_grad():
            tx[B_adv // 2:].normal_(0.0, 0.7)
            te[B_adv // 2:].normal_(0.0, 2.0)

        for outer in range(80):
            # Inner adversary steps (push batch to minimum of current Phi_q)
            for _ in range(10):
                opt_adv.zero_grad()
                C, G, _, _, x = params_to_soft_kernel(tx, te, half_diag=True)
                st = traces_and_stats(C, G, x, max_q=q)
                h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
                mom = compute_zero_on_roweq_moments(C, G, x, st)
                _, Bmat = build_q_basis(q, h, st["sbar"], mom)
                phi = qfact * fredholm_Gq(q, st["T"], h) + (Bmat @ c_param.detach())
                pen = 30.0 * torch.clamp(1.0 / q - st["sbar"], min=0.0) ** 2
                # Focus gradient on worst 128 + mean
                loss_adv = phi.mean() + 2.0 * torch.topk(-phi, k=64).values.mean() * (-1.0) + pen.mean()
                loss_adv.backward()
                opt_adv.step()

            # Defender steps (raise any negative phi_q >= 0 with tiny L1 penalty to snap sparse minimal coeffs!)
            for _ in range(15):
                opt_c.zero_grad()
                with torch.no_grad():
                    C, G, _, _, x = params_to_soft_kernel(tx, te, half_diag=True)
                    st = traces_and_stats(C, G, x, max_q=q)
                    h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
                    mom = compute_zero_on_roweq_moments(C, G, x, st)
                    _, Bmat = build_q_basis(q, h, st["sbar"], mom)
                    base = qfact * fredholm_Gq(q, st["T"], h)
                    valid = st["sbar"] >= 1.0 / q - 1e-4
                phi = base + (Bmat @ c_param)
                viol = torch.clamp(-phi[valid] + 1e-6, min=0.0)
                # Minimal L1 + L2 to prefer smallest/cleanest sufficient correction (never blow up c!)
                loss_c = 500.0 * (viol ** 2).mean() + 20.0 * viol.max() + 1e-4 * c_param.abs().sum() + 1e-6 * (c_param ** 2).sum()
                loss_c.backward()
                opt_c.step()

            # Periodically re-seed worst-25% fresh random starts
            if (outer + 1) % 20 == 0:
                with torch.no_grad():
                    phi_now = base + (Bmat @ c_param)
                    w_min = phi_now[valid].min().item()
                    print(f"    [q={q} outer {outer+1:2d}] worst_phi={w_min:+.6e} | L1(c)={c_param.abs().sum().item():.3f}", flush=True)
                    # Keep worst 384, re-seed 128
                    idx_sort = torch.argsort(phi_now)
                    reseed = idx_sort[-128:]
                    tx[reseed].normal_(0.0, 0.8)
                    te[reseed].normal_(0.0, 2.2)

        # Print discovered sparse coefficients and run fresh adversarial attack against the snapped formula!
        with torch.no_grad():
            c_vals = c_param.detach().cpu().numpy()
            # Keep significant terms (|c| > 0.05) and snap to clean rationals!
            sig_terms = [(b_names[i], float(c_vals[i]), best_rat(c_vals[i], 24)) for i in range(K) if abs(c_vals[i]) > 0.05]
            print(f"  [q={q} DISCOVERED TERMS (raw & snapped)]:", flush=True)
            for nm, v, rat in sig_terms:
                print(f"    {nm:14s}: {v:+10.4f}  (~ {rat})", flush=True)

            # Build snapped rational vector
            c_snap = torch.zeros_like(c_param)
            for i in range(K):
                if abs(c_vals[i]) > 0.15:
                    f = Fraction(float(c_vals[i])).limit_denominator(12)
                    c_snap[i] = float(f)

        # Fresh hard adversarial stress test against BOTH learned c_param AND snapped c_snap!
        def stress_test_c(label, c_vec):
            tx_s = (torch.randn(512, n_adv + 2, device=device) * 0.7).requires_grad_(True)
            te_s = (torch.randn(512, n_adv + 2, n_adv + 2, 3, device=device) * 2.5).requires_grad_(True)
            opt_s = torch.optim.Adam([tx_s, te_s], lr=0.06)
            for _ in range(300):
                opt_s.zero_grad()
                C, G, _, _, x = params_to_soft_kernel(tx_s, te_s, half_diag=True)
                st = traces_and_stats(C, G, x, max_q=q)
                h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
                mom = compute_zero_on_roweq_moments(C, G, x, st)
                _, Bmat = build_q_basis(q, h, st["sbar"], mom)
                phi = qfact * fredholm_Gq(q, st["T"], h) + (Bmat @ c_vec)
                pen = 40.0 * torch.clamp(1.0 / q - st["sbar"], min=0.0) ** 2
                (phi + pen).mean().backward()
                opt_s.step()
            with torch.no_grad():
                C, G, _, _, x = params_to_soft_kernel(tx_s, te_s, half_diag=True)
                st = traces_and_stats(C, G, x, max_q=q)
                h = torch.clamp(q * st["sbar"] - 1.0, min=0.0)
                mom = compute_zero_on_roweq_moments(C, G, x, st)
                _, Bmat = build_q_basis(q, h, st["sbar"], mom)
                phi = qfact * fredholm_Gq(q, st["T"], h) + (Bmat @ c_vec)
                valid = st["sbar"] >= 1.0 / q - 1e-4
                wmin = phi[valid].min().item()
                print(f"    [Fresh Stress {label:10s}] n={n_adv+2}, 512 starts x 300 steps -> min Phi_{q} = {wmin:+.6e}", flush=True)
                return wmin

        w_raw = stress_test_c("learned", c_param.detach())
        w_snap = stress_test_c("snapped", c_snap)

        # ALSO test PURE 1-TERM / 2-TERM CLEAN CANDIDATES explicitly!
        if q == 4:
            # Test pure +12 h mu2 + c1 * ds_Mds + c2 * mu3 + c3 * mu2!
            for desc, pairs in [
                ("12*h*mu2", [("h*mu2", 12.0)]),
                ("12*h*mu2 + 12*sbar*mu2", [("h*mu2", 12.0), ("sbar*mu2", 12.0)]),
                ("12*h*mu2 + 4*mu2", [("h*mu2", 12.0), ("mu2", 4.0)]),
                ("12*h*mu2 + 12*ds_Mds + 12*Mds2", [("h*mu2", 12.0), ("ds_Mds", 12.0), ("Mds2", 12.0)]),
                ("16*h*mu2 + 6*mu2", [("h*mu2", 16.0), ("mu2", 6.0)]),
            ]:
                cv = torch.zeros(K, device=device)
                for nm, val in pairs:
                    cv[b_names.index(nm)] = val
                stress_test_c(desc[:10], cv)
                print(f"      (candidate formula: {desc})", flush=True)

        results[f"q{q}"] = {
            "raw_min": raw_min,
            "learned_stress_min": w_raw,
            "snapped_stress_min": w_snap,
            "terms": sig_terms,
            "elapsed_s": round(time.time() - tq, 1),
        }

    print(f"\n[Weapon 3 done in {time.time()-t0:.1f}s]", flush=True)
    return results


def main():
    dev = require_cuda()
    benches = build_benchmark_kernels(dev)
    verify_hodge_identity_gpu(benches)

    out = {}
    out["weapon1"] = run_weapon1(dev, benches)
    out["weapon2"] = run_weapon2(dev, benches)
    out["weapon3"] = run_weapon3(dev)

    with open("/content/coffee_drop_gpu_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\nALL 3 GPU PROOF-WEAPON SYNTHESIZERS COMPLETE. Saved /content/coffee_drop_gpu_results.json", flush=True)


if __name__ == "__main__":
    main()
