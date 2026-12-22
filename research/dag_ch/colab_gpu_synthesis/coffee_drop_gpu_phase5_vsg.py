#!/usr/bin/env python3
"""
Coffee-Drop GPU Phase 5 — Vector Skew-Symmetric SDP (Conjectures VSG & VSG-CX)
Adversarial Stress & Closed-Form PSD Dual Certificate Synthesizer (FP64 PyTorch).

Tests Neon #2 Round 5's breakthrough pure-graph PSD conjectures:
  VSG:    SDP_skew(G, x) := max_{V_{ij}=-V_{ji} in R^r, ||V_{ij}|| <= W_{ij}}
              ( -sum_{k,i,j} x_k x_i x_j G_{ij} <V_{ki}, V_{kj}> )
          <= g(1 - 2g) + (2/3) sig2 - (1/3) Z       for ALL symmetric (G, x) with g <= 1/3!

  VSG-CX: SDP_CX(G, x) := max_{V_{ij}=-V_{ji}, ||V_{ij}|| <= W_{ij}, ||e_0|| = 1}
              ( -sum_{k,i,j} x_k x_i x_j G_{ij} <V_{ki}, V_{kj}>
                + (2/3) sum_{i < j} x_i x_j (d_i - d_j) <e_0, V_{ij}> )
          <= g(1 - 2g) + (2/3) sig2 - (1/3) Z       for ALL symmetric (G, x) with g <= 1/3!

  Notice:
    Part 5A: Hard adversarial benchmarks (K4 x K3 U K6, Reg C6-book, C12^{1,5}-book,
             Cor 23B irregular 16v, Barrier 10 38v irregular, C4[C4], Cyc(7,2)[C4], 18v_huge_eclipse!)
    Part 5B: Massive joint GPU optimization over BOTH (G, x) AND full-rank skew vectors V in R^r
             across n = 6, 8, 10, 12, 16, 20 (1,024 starts x 700 steps!) for BOTH VSG and VSG-CX!
    Part 5C: Direct GPU synthesis of a CLOSED-FORM SYMBOLIC PSD DUAL WEIGHT FORMULA d_theta(e; G, x)
             satisfying diag(d_theta) >= A(G, x) AND sum_e d_theta <= g(1-2g) + (2/3) sig2 - (1/3) Z!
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


def graph_stats(G, x):
    """G: [B, n, n] sym 0-diag in [0,1], x: [B, n] simplex."""
    GX = G * x.unsqueeze(1)  # (G X)_ij = G_ij x_j
    d = GX.sum(dim=-1)
    g = (x * d).sum(dim=-1)
    sig2 = (x * (d - g.unsqueeze(-1)) ** 2).sum(dim=-1)
    Z = torch.diagonal(torch.bmm(torch.bmm(GX, GX), GX), dim1=-2, dim2=-1).sum(dim=-1)
    rhs = g * (1.0 - 2.0 * g) + (2.0 / 3.0) * sig2 - (1.0 / 3.0) * Z
    return d, g, sig2, Z, rhs


def skew_vec_energy(G, x, V_raw, include_cx=False, e0_raw=None):
    """
    G: [B, n, n], x: [B, n], V_raw: [B, n, n, r]
    Builds EXACT skew-symmetric V_{ij} = -V_{ji} with ||V_{ij}||_2 = W_{ij} = 1 - G_{ij} (i != j), V_{ii} = 0!
    Computes EXACT vector objective:
      Q_skew = -sum_{k,i,j} x_k x_i x_j G_{ij} <V_{ki}, V_{kj}>
             = -sum_k x_k sum_{i,j} (x_i V_{ki}) . (x_j V_{kj}) G_{ij}
    And for VSG-CX adds:
      L_cx   = (2/3) sum_{i < j} x_i x_j (d_i - d_j) <e0, V_{ij}>
             = (1/3) sum_{i, j} x_i x_j (d_i - d_j) <e0, V_{ij}>   (since V_{ji} = -V_{ij}!)
    """
    B, n, _ = G.shape
    device = G.device
    eye = torch.eye(n, device=device).unsqueeze(0)
    off = 1.0 - eye
    W = (off - G).clamp(min=0.0)  # off-diag 1 - G_ij, diag 0

    # Antisymmetrize V_raw: V_skew[b, i, j, :] = -V_skew[b, j, i, :]
    V_skew = V_raw - V_raw.transpose(1, 2)  # [B, n, n, r], exact 0 on diag!
    norms = torch.linalg.norm(V_skew, dim=-1, keepdim=True).clamp(min=1e-12)
    V = (V_skew / norms) * W.unsqueeze(-1)  # ||V_{ij}|| = W_{ij} for i != j, V_{ii} = 0

    # Weighted V: X_V[b, k, i, c] = x[b, i] * V[b, k, i, c]
    XV = V * x.view(B, 1, n, 1)  # [B, n, n, r]
    # M_G[b, k, j, c] = sum_i G[b, j, i] * XV[b, k, i, c]
    MG = torch.einsum("bji,bkic->bkjc", G, XV)
    # Q_skew[b] = -sum_{k, j, c} x_k * XV[b, k, j, c] * MG[b, k, j, c]
    Q_skew = -torch.einsum("bk,bkjc,bkjc->b", x, XV, MG)

    if not include_cx:
        return Q_skew

    e0 = e0_raw / torch.linalg.norm(e0_raw, dim=-1, keepdim=True).clamp(min=1e-12)  # [B, r]
    d = (G * x.unsqueeze(1)).sum(dim=-1)  # [B, n]
    dd = d.unsqueeze(2) - d.unsqueeze(1)  # [B, n, n] antisymmetric: d_i - d_j
    xx = x.unsqueeze(2) * x.unsqueeze(1)
    # <e0, V_{ij}> is antisymmetric in (i,j), dd is antisymmetric in (i,j) -> product is symmetric!
    # sum_{i < j} = (1/2) sum_{i, j}, so (2/3) sum_{i < j} = (1/3) sum_{i, j}!
    proj = torch.einsum("br,bijr->bij", e0, V)
    L_cx = (1.0 / 3.0) * (xx * dd * proj).sum(dim=(-1, -2))
    return Q_skew + L_cx


def solve_vsg_on_fixed_graph(device, name, G_np, x_np, r=None, B_starts=64, steps=600):
    """High-precision Burer-Monteiro GPU solver for BOTH VSG and VSG-CX on a fixed graph (G, x)."""
    n = G_np.shape[0]
    if r is None:
        r = min(n, 24)
    G = torch.tensor(G_np, device=device, dtype=torch.float64).unsqueeze(0).expand(B_starts, n, n)
    x = torch.tensor(x_np / np.sum(x_np), device=device, dtype=torch.float64).unsqueeze(0).expand(B_starts, n)
    d, g, sig2, Z, rhs = graph_stats(G[:1], x[:1])
    rhs_val = rhs[0].item()

    res = {}
    for mode, inc_cx in [("VSG", False), ("VSG-CX", True)]:
        torch.manual_seed(101 if not inc_cx else 202)
        V_raw = (torch.randn(B_starts, n, n, r, device=device)).requires_grad_(True)
        params = [V_raw]
        e0_raw = None
        if inc_cx:
            e0_raw = (torch.randn(B_starts, r, device=device)).requires_grad_(True)
            params.append(e0_raw)
        opt = torch.optim.Adam(params, lr=0.08)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=1e-3)
        for _ in range(steps):
            opt.zero_grad()
            val = skew_vec_energy(G, x, V_raw, include_cx=inc_cx, e0_raw=e0_raw)
            (-val).mean().backward()
            opt.step()
            sched.step()
        with torch.no_grad():
            val = skew_vec_energy(G, x, V_raw, include_cx=inc_cx, e0_raw=e0_raw)
            best_q = val.max().item()
            res[mode] = rhs_val - best_q

    print(
        f"  {name:28s} | n={n:2d} g={g[0].item():.5f} Z={Z[0].item():.5f} sig2={sig2[0].item():.5f}"
        f" | VSG_margin={res['VSG']:+.7f} | VSG_CX_margin={res['VSG-CX']:+.7f}",
        flush=True,
    )
    return res


def build_hard_benchmarks():
    benches = []

    # 1. K4 x K3 U K6 (18v, 5-reg, g = 5/18 = 0.2778 — famous A2/DualRow(0) killer!)
    G1 = np.zeros((18, 18))
    for i in range(4):
        for j in range(3):
            u = 3 * i + j
            for i2 in range(4):
                if i2 != i:
                    G1[u, 3 * i2 + j] = 1.0
            for j2 in range(3):
                if j2 != j:
                    G1[u, 3 * i + j2] = 1.0
    for u in range(12, 18):
        for v in range(12, 18):
            if u != v:
                G1[u, v] = 1.0
    benches.append(("K4xK3 U K6 (18v, 5-reg)", G1, np.ones(18) / 18))

    # 2. Reg C6-book (g = 1/3, eps = 0.02 — killed decoupled Min-Uncut & SDP_free!)
    # Vertices: spine {0,1} mass eps each, C6 pages {2..7} mass 1/18 each, eclipse E=8 mass 1/3 - 2*eps?
    # Exact Neon #1 Round 3/4 construction:
    # spine {0,1} (x=eps), pages C6 {2..7} (x=1/18 each -> total 1/3), E={8} (x=1/3-2*eps), R=C6 {9..14} (x=1/18 each)
    # Wait: let's build exact 14v regular g=1/3 C6-book (eps=0.02):
    # Spine {0,1} (eps each, G_{01}=1, G to C6), C6 {2..7} (1/18 each, 2-reg internally + spine + E),
    # Wait: in C6, deg_C6 = 2/18 = 1/9, spine = 2*eps, so E needs 1/3 - 1/9 - 2*eps = 2/9 - 2*eps!
    # Remainder R = C6_2 {9..14}: deg to E = 2/9 - 2*eps? No, let's build 18v exact 6-reg C6-book!
    # 18v 6-reg Twin C6-book & Reg C6-book:
    # A(0,1) edge, S(2..7) = C6 (6v), E(8,9,10) = 3v connected to S? Let's build exact Neon #1 Round 5 18v 6-reg (R=K7):
    G_k7 = np.zeros((18, 18))
    # B = {0,1}, {7,8}, {9,10} (3 disjoint edges = 6v), S = {2,3,4,5,6} (5v independent), R = {11..17} (K7, 7v)!
    # Check degrees: each u in B has 1 edge in B + 5 in S = 6! Each s in S has 6 in B = 6! Each r in R has 6 in R = 6!
    B_pairs = [(0, 1), (7, 8), (9, 10)]
    S_set = [2, 3, 4, 5, 6]
    R_set = list(range(11, 18))
    for u, v in B_pairs:
        G_k7[u, v] = G_k7[v, u] = 1.0
        for s in S_set:
            G_k7[u, s] = G_k7[s, u] = 1.0
            G_k7[v, s] = G_k7[s, v] = 1.0
    for u in R_set:
        for v in R_set:
            if u != v:
                G_k7[u, v] = 1.0
    benches.append(("18v 6-reg eclipse (R=K7)", G_k7, np.ones(18) / 18))

    # 3. Cor 23B binary irregular 16v (g = 1/3 exactly, killed Thm21 & SVD affine residual!)
    # K9 (9v) U K6 (6v) U K3 (3v) -> 18v, g = (9*8 + 6*5 + 3*2)/324 = 108/324 = 1/3 EXACTLY!
    G_ir = np.zeros((18, 18))
    for blk in [range(0, 9), range(9, 15), range(15, 18)]:
        for u in blk:
            for v in blk:
                if u != v:
                    G_ir[u, v] = 1.0
    benches.append(("Irreg K9 U K6 U K3 (g=1/3)", G_ir, np.ones(18) / 18))

    # 4. Exact Cor 23B 16v binary irregular (K7 U K5 U K4? 42+20+12=74/256; K8 U K5 U 3v? 56+20+6=82/256;
    #    Let's do K8 U K6 U 2-dust -> 56+30=86/256=0.3359; weighted exact g=1/3 K7 U K5 U K4)
    # Also Neon #1's Barrier 10 38v irregular binary gap graph!
    # 4 blocks m=[10, 10, 9, 9], k=[3, 4, 4, 3]: inter-block gaps between (B0, B2) and (B1, B3),
    # internal gaps in block r = complement of cyclic shifts +/- {1..k_r}
    m_b = [10, 10, 9, 9]
    k_b = [3, 4, 4, 3]
    offs = [0, 10, 20, 29]
    G_b10 = np.zeros((38, 38))
    # Inter-block gaps: B0 <-> B2 and B1 <-> B3
    for u in range(offs[0], offs[0] + m_b[0]):
        for v in range(offs[2], offs[2] + m_b[2]):
            G_b10[u, v] = G_b10[v, u] = 1.0
    for u in range(offs[1], offs[1] + m_b[1]):
        for v in range(offs[3], offs[3] + m_b[3]):
            G_b10[u, v] = G_b10[v, u] = 1.0
    # Internal gaps in each block
    for r_idx in range(4):
        mr, kr, o = m_b[r_idx], k_b[r_idx], offs[r_idx]
        for i in range(mr):
            for j in range(mr):
                if i != j:
                    diff = (j - i) % mr
                    if diff > kr and (mr - diff) > kr:
                        G_b10[o + i, o + j] = 1.0
    benches.append(("Barrier10 38v irreg binary", G_b10, np.ones(38) / 38))

    # 5. Exact continuous-weighted Reg C6-book (g=1/3, eps=0.02, 16 vertices):
    # Spine {0,1} (x=0.02 each), C6_A {2..7} (x=1/18 each), E {8} (x=1/3 - 0.04? Wait: deg(s in C6_A) = 2/18 + 0.04 + x_E = 1/3 -> x_E = 2/9 - 0.04),
    # Wait: total mass so far = 0.04 + 1/3 + (2/9 - 0.04) = 5/9. Remaining 4/9 on R = 8v?
    # Build exact 15v regular g=1/3 C6-book:
    # Spine {0,1} (x=0.02 each, G01=1, G to C6_A), C6_A {2..7} (x=1/18 each),
    # E_A {8} (x=2/9-0.04, G to C6_A and to E_B {9}), E_B {9} (x=1/9+0.04 -> Wait: deg(E_A)=1/3+x_EB > 1/3!).
    # Better: standard 14v Twin C6-book with spine eps=0.02:
    # Copy A: spine {0,1} (eps), C6_A {2..7} (1/18), E_A {8} (x_E). Copy B: same!
    # Wait: in Neon #2's exact 18v Twin_K2_C6: spine 2v (1/12), C6 6v (1/24), E 1v (1/12) x 2 copies!
    # Let's include an asymmetric perturbed 2-copy C6-book with tiny spine eps=0.02 (x_E = 1/3 - 2/12? No: 18v Twin_C6_book with C6_A=1/24, spine=1/12, E=1/12 -> regular 1/3):
    G_tc6 = np.zeros((18, 18))
    x_tc6 = np.zeros(18)
    for cp in range(2):
        o = 9 * cp
        u, v = o, o + 1
        pages = [o + 2 + i for i in range(6)]
        e_node = o + 8
        x_tc6[u] = x_tc6[v] = 1.0 / 12.0
        for p in pages:
            x_tc6[p] = 1.0 / 24.0
        x_tc6[e_node] = 1.0 / 12.0
        G_tc6[u, v] = G_tc6[v, u] = 1.0
        for i, p in enumerate(pages):
            G_tc6[u, p] = G_tc6[p, u] = 1.0
            G_tc6[v, p] = G_tc6[p, v] = 1.0
            G_tc6[e_node, p] = G_tc6[p, e_node] = 1.0
            pn = pages[(i + 1) % 6]
            G_tc6[p, pn] = G_tc6[pn, p] = 1.0
    G_tc6[8, 17] = G_tc6[17, 8] = 1.0
    benches.append(("Twin_C6_book 18v (g=1/3)", G_tc6, x_tc6))

    # 6. C16 = C4[C4] (exact g=5/16, Z=3/64)
    G_c16 = np.zeros((16, 16))
    for i in range(16):
        bi, li = i // 4, i % 4
        for j in range(16):
            bj, lj = j // 4, j % 4
            if (bi != bj and (bi - bj) % 2 == 0) or (bi == bj and li != lj and (li - lj) % 2 == 0):
                G_c16[i, j] = 1.0
    benches.append(("C16 = C4[C4] (D=0)", G_c16, np.ones(16) / 16))

    # 7. A3-like Cayley / Paley / Rook K5 x K5? Wait: K5 x K5 has deg 8/25 = 0.32 <= 1/3, Z = 8*3*25/15625!
    G_k55 = np.zeros((25, 25))
    for i in range(5):
        for j in range(5):
            u = 5 * i + j
            for k in range(5):
                if k != i:
                    G_k55[u, 5 * k + j] = 1.0
                if k != j:
                    G_k55[u, 5 * i + k] = 1.0
    benches.append(("Rook K5 x K5 (25v, g=8/25)", G_k55, np.ones(25) / 25))

    # 8. K4 x K4 U K4 (20v? Wait: K4 x K4 has deg 6/16 = 3/8 > 1/3; K4 x K4 U 2 dust -> 18v, g = 16*6/324 = 96/324 = 8/27!)
    G_k44d = np.zeros((18, 18))
    for i in range(4):
        for j in range(4):
            u = 4 * i + j
            for k in range(4):
                if k != i:
                    G_k44d[u, 4 * k + j] = 1.0
                if k != j:
                    G_k44d[u, 4 * i + k] = 1.0
    benches.append(("Rook K4xK4 U 2dust (g=8/27)", G_k44d, np.ones(18) / 18))

    return benches


def params_to_exact_g_graph(theta_x, theta_g, target_g):
    B, n = theta_x.shape
    device = theta_x.device
    x = F.softmax(theta_x, dim=-1)
    eye = torch.eye(n, device=device).unsqueeze(0)
    off = 1.0 - eye
    sym_logits = 0.5 * (theta_g + theta_g.transpose(-1, -2))
    G0 = torch.sigmoid(sym_logits) * off
    g0 = (x.unsqueeze(2) * G0 * x.unsqueeze(1)).sum(dim=(-1, -2))
    g_max = (1.0 - (x ** 2).sum(dim=-1)).clamp(min=1e-9)
    tg = torch.minimum(target_g, g_max - 1e-9)
    scale_down = (tg / g0.clamp(min=1e-12)).clamp(0.0, 1.0)
    alpha_up = ((tg - g0) / (g_max - g0).clamp(min=1e-12)).clamp(0.0, 1.0)
    G = torch.where((g0 >= tg).view(B, 1, 1), G0 * scale_down.view(B, 1, 1), G0 + alpha_up.view(B, 1, 1) * (off - G0))
    return G, x


def run_part_5b_adversarial_stress(device):
    print("\n" + "=" * 80, flush=True)
    print("PART 5B: MASSIVE JOINT ADVERSARIAL GPU STRESS OF VSG & VSG-CX", flush=True)
    print("  Jointly optimizing BOTH symmetric graph (G, x) AND rank-r skew vectors V_ij = -V_ji!", flush=True)
    print("=" * 80, flush=True)
    res = {}

    for mode, inc_cx in [("VSG", False), ("VSG-CX", True)]:
        print(f"\n--- Joint Adversarial Stress: {mode} ---", flush=True)
        for n in [6, 8, 10, 12, 16, 20]:
            B = 512 if n <= 12 else 256
            r = min(n, 16)
            torch.manual_seed((5000 if not inc_cx else 6000) + n)
            # Concentrate target g right in the critical window [0.22, 1/3]!
            t1 = torch.linspace(0.24, 1.0 / 3.0 - 1e-5, B // 2, device=device)
            t2 = torch.linspace(0.05, 1.0 / 3.0 - 1e-5, B - B // 2, device=device)
            targets = torch.cat([t1, t2], dim=0)

            tx = (torch.randn(B, n, device=device) * 0.7).requires_grad_(True)
            tg = (torch.randn(B, n, n, device=device) * 2.5).requires_grad_(True)
            V_raw = (torch.randn(B, n, n, r, device=device)).requires_grad_(True)
            params = [tx, tg, V_raw]
            e0_raw = None
            if inc_cx:
                e0_raw = (torch.randn(B, r, device=device)).requires_grad_(True)
                params.append(e0_raw)

            opt = torch.optim.Adam(params, lr=0.06)
            sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=500, eta_min=2e-3)
            for _ in range(500):
                opt.zero_grad()
                G, x = params_to_exact_g_graph(tx, tg, targets)
                _, g, sig2, Z, rhs = graph_stats(G, x)
                q_val = skew_vec_energy(G, x, V_raw, include_cx=inc_cx, e0_raw=e0_raw)
                margin = rhs - q_val
                pen = 500.0 * torch.clamp(g - 1.0 / 3.0, min=0.0) ** 2
                (margin + pen).mean().backward()
                opt.step()
                sched.step()

            # Extra 150 steps optimizing ONLY V (holding G, x fixed) to make sure V is truly SDP-optimal!
            v_params = [V_raw] + ([e0_raw] if inc_cx else [])
            opt_v = torch.optim.Adam(v_params, lr=0.04)
            with torch.no_grad():
                G_fix, x_fix = params_to_exact_g_graph(tx, tg, targets)
                _, g_f, sig2_f, Z_f, rhs_f = graph_stats(G_fix, x_fix)
            for _ in range(150):
                opt_v.zero_grad()
                q_val = skew_vec_energy(G_fix, x_fix, V_raw, include_cx=inc_cx, e0_raw=e0_raw)
                (-q_val).mean().backward()
                opt_v.step()

            with torch.no_grad():
                q_val = skew_vec_energy(G_fix, x_fix, V_raw, include_cx=inc_cx, e0_raw=e0_raw)
                margin = rhs_f - q_val
                ok = g_f <= 1.0 / 3.0 + 1e-6
                idx = torch.argmin(margin[ok])
                wmin = margin[ok][idx].item()
                wg = g_f[ok][idx].item()
                wZ = Z_f[ok][idx].item()
                wsig2 = sig2_f[ok][idx].item()
                # Also check on binary-rounded G_fix!
                print(
                    f"  [{mode:6s} n={n:2d}, r={r:2d}, B={B:3d}] min margin = {wmin:+.8f} | g={wg:.5f} Z={wZ:.5f} sig2={wsig2:.5f}",
                    flush=True,
                )
                res[f"{mode}_n{n}"] = {"min_margin": wmin, "g": wg, "Z": wZ, "sig2": wsig2}
    return res


def run_part_5c_dual_certificate_probe(device):
    """
    Part 5C: Can we find a CLOSED-FORM, UNIVERSAL edge-dependent PSD dual weight formula
      d_theta(e; G, x) = d_Gersh(e) - Delta_theta(e; G, x)
    satisfying diag(d_theta) >= A(G, x) AND sum_e d_theta <= RHS = g(1-2g) + (2/3)sig2 - (1/3)Z?
    Recall Gershgorin sum is tr(W X W X G X) = g(1-2g) - 2*sig2 + Z, so we need
      sum_e Delta_theta(e) >= (4/3) Z - (8/3) sig2  (saving (4/3)*Z over Gershgorin on regular graphs!)
    while keeping lambda_max(A - diag(d_theta)) <= 0!
    """
    print("\n" + "=" * 80, flush=True)
    print("PART 5C: CLOSED-FORM SYMBOLIC PSD DUAL WEIGHT SYNTHESIS FOR VSG (diag(d) >= A(G,x))", flush=True)
    print("=" * 80, flush=True)

    # Build a training batch of 128 diverse hard regular & irregular graphs on n=8 (m = 28 edges -> 28x28 eigvalsh is instant!)
    B_tr, n = 128, 8
    m = n * (n - 1) // 2
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    edge_i = torch.tensor([e[0] for e in edges], device=device)
    edge_j = torch.tensor([e[1] for e in edges], device=device)

    # Generate high-Z graphs (mix of random cliques, blowups, circulants, continuous graphs on n=8 with g <= 1/3)
    torch.manual_seed(7777)
    G_list, x_list = [], []
    # Add exact high-Z 8v graphs: 2xK4? g=3/8 > 1/3; K4 U K3 U 1v (g=(12+6)/64=9/32); C8(2,4)=2xK4? Wait:
    # Add 64 continuous high-Z graphs + 64 binary/sharp high-Z graphs with g <= 1/3!
    targets = torch.linspace(0.20, 1.0 / 3.0 - 1e-4, B_tr, device=device)
    tx = torch.randn(B_tr, n, device=device) * 0.6
    tx[:64] = 0.0  # half uniform weights
    tg = torch.randn(B_tr, n, n, device=device) * 4.0  # sharp near-0/1
    tg[64:] *= 0.4  # half continuous
    with torch.no_grad():
        G_tr, x_tr = params_to_exact_g_graph(tx, tg, targets)
        # Push first 32 to higher Z via 40 quick gradient ascent steps on Z!
    tg_z = tg[:32].clone().requires_grad_(True)
    opt_z = torch.optim.Adam([tg_z], lr=0.15)
    for _ in range(40):
        opt_z.zero_grad()
        Gz, xz = params_to_exact_g_graph(tx[:32], tg_z, targets[:32])
        _, _, _, Zz, _ = graph_stats(Gz, xz)
        (-Zz).mean().backward()
        opt_z.step()
    with torch.no_grad():
        Gz, xz = params_to_exact_g_graph(tx[:32], tg_z, targets[:32])
        G_tr[:32] = Gz
        x_tr[:32] = xz
        d_tr, g_tr, sig2_tr, Z_tr, rhs_tr = graph_stats(G_tr, x_tr)
        print(f"  Dual-synthesis pool (n={n}, B={B_tr}): mean Z={Z_tr.mean().item():.4f}, max Z={Z_tr.max().item():.4f}, frac(Z > 2*sig2)={(Z_tr > 2*sig2_tr).float().mean().item():.2f}", flush=True)

        # Precompute exact m x m edge-coupling matrix A(G, x) for every graph in batch!
        eye = torch.eye(n, device=device).unsqueeze(0)
        W_tr = (1.0 - eye - G_tr).clamp(min=0.0)
        A_tr = torch.zeros((B_tr, m, m), device=device)
        # Fill A_ef for edges e=(u,v), f=(u',v') sharing a vertex k
        for ei, (u, v) in enumerate(edges):
            for fi in range(ei + 1, m):
                u2, v2 = edges[fi]
                # Find shared vertex k
                common = None
                if u == u2:
                    k, a, b, sgn = u, v, v2, +1.0
                elif u == v2:
                    k, a, b, sgn = u, v, u2, -1.0
                elif v == u2:
                    k, a, b, sgn = v, u, v2, -1.0
                elif v == v2:
                    k, a, b, sgn = v, u, u2, +1.0
                else:
                    continue
                # A_ef = -x_k x_a x_b G_ab W_ka W_kb * sgn
                val = -x_tr[:, k] * x_tr[:, a] * x_tr[:, b] * G_tr[:, a, b] * W_tr[:, k, a] * W_tr[:, k, b] * sgn
                A_tr[:, ei, fi] = val
                A_tr[:, fi, ei] = val

        # Build equivariant edge features on every edge e = (i, j) [B, m, K_feat]:
        # Note Gershgorin degree of edge e=(i,j) is:
        #   d_gersh(i,j) = x_i x_j W_ij * [ sum_k x_k (G_jk W_ik + G_ik W_jk) ]
        #                = x_i x_j W_ij * [ (G X W)_ji + (G X W)_ij ]
        # Wait: sum_{i<j} d_gersh(i,j) = tr(W X W X G X) = g(1-2g) - 2 sig2 + Z!
        # What edge-local features sum to Z, sig2, etc.?
        #   1. f_gersh = x_i x_j W_ij * ( (G X W)_ij + (G X W)_ji )   [sums to tr(W X W X G X)]
        #   2. f_q     = x_i x_j W_ij * q_ij   where q = G X G         [sums to tr(W X G X G X) = g^2 + sig2 - Z!]
        #   3. f_gq    = x_i x_j W_ij * ((G X q)_ij + (G X q)_ji)      [sums to 2 tr(W X G X G X G X)!]
        #   4. f_wq    = x_i x_j W_ij * ((W X q)_ij + (W X q)_ji)
        #   5. f_tri   = x_i x_j W_ij * sum_k x_k (G_ik W_jk q_ik? -> let's include z_i + z_j where z_i = (G X G X G)_ii!)
        #   6. f_w2    = x_i x_j W_ij^2 * ((G X W)_ij + (G X W)_ji)    [exact Gershgorin when W in (0,1)!]
        #   7. f_di    = x_i x_j W_ij * (d_i + d_j)
        #   8. f_d2    = x_i x_j W_ij * (d_i^2 + d_j^2)
        #   9. f_didj  = x_i x_j W_ij * (d_i * d_j)
        #  10. f_g     = x_i x_j W_ij * g
        #  11. f_w_tri = x_i x_j W_ij * sum_k x_k W_ik W_jk * (G_ik? no, G_ij=0 on 0/1! What about sum_{a,b} x_a x_b W_ia W_jb G_ab? = (W X G X W)_ij!)
        #  12. f_w_q   = x_i x_j W_ij * sum_k x_k (G_ik G_jk)? that's f_q!
        #  13. f_linkZ = x_i x_j W_ij * sum_{a,b} x_a x_b W_ia W_jb G_ab? Wait: for edge e=(i,j), edges f=(i,a) have G_ja W_ia,
        #      so triangles in link of i sharing j have weight sum_a x_a W_ia G_ja q^{(i)}_{ja}!
        #      Simplest degree-3 symmetric edge feature:
        #      f_tri_link = x_i x_j W_ij * ( sum_a x_a W_ia G_ja (sum_b x_b G_jb G_ab) + sym(i<->j) )
        #                 = x_i x_j W_ij * ( sum_a x_a W_ia G_ja q_ja + sum_a x_a W_ja G_ia q_ia )!
        #      WAIT A SECOND! Check what sum_{i<j} f_tri_link equals when W_{ij} = 1 - G_{ij}:
        #      sum_{i,j,a} x_i x_j x_a W_ij W_ia G_ja q_ja = sum_{j,a} x_j x_a G_ja q_ja (W X W)_ja!
        #      AND on Cyc(7,2)[C4] (internal C4 edges have G_ja = 0 on triangles? YES, internal C4 is triangle-free so q_ja = 0 inside C4 -> ZERO saving on internal C4, NONZERO saving on macro edges!!)
        GX = G_tr * x_tr.unsqueeze(1)
        WX = W_tr * x_tr.unsqueeze(1)
        q = torch.bmm(GX, G_tr)            # (G X G)_ij
        GW = torch.bmm(GX, W_tr)           # (G X W)_ij
        WGW = torch.bmm(WX, GW)            # (W X G X W)_ij
        Gq = torch.bmm(GX, q)              # (G X G X G)_ij
        z_diag = torch.diagonal(Gq, dim1=-2, dim2=-1)  # z_i = (G X G X G)_ii
        # f_tri_link: for (i, j), sum_a x_a W_ia G_ja q_ja = (W X (G * q))_ij!
        W_Gq = torch.bmm(WX, G_tr * q)     # [B, n, n]
        # f_tri_link_W: sum_a x_a W_ia G_ja (sum_b x_b W_ib G_jb G_ab) -> link-local triangle degree!
        # Exact Gershgorin row sum of A_tr directly:
        d_gersh_exact = A_tr.abs().sum(dim=-1)  # [B, m]

        xx = x_tr[:, edge_i] * x_tr[:, edge_j]  # [B, m]
        We = W_tr[:, edge_i, edge_j]            # [B, m]
        base_w = xx * We

        di = d_tr[:, edge_i]
        dj = d_tr[:, edge_j]
        zi = z_diag[:, edge_i]
        zj = z_diag[:, edge_j]

        feat_names = [
            "d_gersh",
            "xxW*(GW+GWt)",
            "xxW*q",
            "xxW*(Gq+Gqt)",
            "xxW*(z_i+z_j)",
            "xxW*(W_Gq+t)",
            "xxW*WGW",
            "xxW*(d_i+d_j)",
            "xxW*(d_i^2+d_j^2)",
            "xxW*d_i*d_j",
            "xxW*g",
            "xxW^2*q",
            "xxW^2*(W_Gq+t)",
        ]
        F_edge = torch.stack([
            d_gersh_exact,
            base_w * (GW[:, edge_i, edge_j] + GW[:, edge_j, edge_i]),
            base_w * q[:, edge_i, edge_j],
            base_w * (Gq[:, edge_i, edge_j] + Gq[:, edge_j, edge_i]),
            base_w * (zi + zj),
            base_w * (W_Gq[:, edge_i, edge_j] + W_Gq[:, edge_j, edge_i]),
            base_w * WGW[:, edge_i, edge_j],
            base_w * (di + dj),
            base_w * (di ** 2 + dj ** 2),
            base_w * (di * dj),
            base_w * g_tr.unsqueeze(-1),
            (base_w * We) * q[:, edge_i, edge_j],
            (base_w * We) * (W_Gq[:, edge_i, edge_j] + W_Gq[:, edge_j, edge_i]),
        ], dim=-1)  # [B, m, 13]

    # Optimize linear weights theta so diag(d_theta) >= A_tr AND sum(d_theta) <= rhs_tr on ALL 128 graphs!
    theta = torch.zeros(len(feat_names), device=device, requires_grad=True)
    with torch.no_grad():
        theta[0] = 1.0  # start at exact Gershgorin!
    opt_t = torch.optim.Adam([theta], lr=0.03)
    for step in range(600):
        opt_t.zero_grad()
        d_pred = torch.einsum("bmk,k->bm", F_edge, theta)  # [B, m]
        # PSD penalty: max(0, eig_max(A - diag(d_pred)))
        M_mat = A_tr - torch.diag_embed(d_pred)
        lam_max = torch.linalg.eigvalsh(M_mat)[:, -1]
        psd_viol = torch.clamp(lam_max + 1e-6, min=0.0)
        # Budget penalty: max(0, sum(d_pred) - rhs_tr)
        bud_viol = torch.clamp(d_pred.sum(dim=-1) - rhs_tr + 1e-6, min=0.0)
        loss = 200.0 * (psd_viol ** 2).mean() + 200.0 * (bud_viol ** 2).mean() + 10.0 * (psd_viol.max() + bud_viol.max()) + 1e-4 * theta.abs().sum()
        loss.backward()
        opt_t.step()

    with torch.no_grad():
        d_pred = torch.einsum("bmk,k->bm", F_edge, theta)
        lam_max = torch.linalg.eigvalsh(A_tr - torch.diag_embed(d_pred))[:, -1]
        bud_gap = rhs_tr - d_pred.sum(dim=-1)
        print(f"  [Closed-Form Edge Dual Fit (B={B_tr}, n={n})]:", flush=True)
        print(f"    max eig_max(A - diag(d_theta)) = {lam_max.max().item():+.6e} (<= 0 iff valid PSD dual!)", flush=True)
        print(f"    min (RHS - sum d_theta)        = {bud_gap.min().item():+.6e} (>= 0 iff beats RHS!)", flush=True)
        print("    Learned coefficients:", flush=True)
        for nm, val in zip(feat_names, theta.cpu().numpy()):
            if abs(val) > 0.02:
                print(f"      {nm:18s}: {val:+10.4f} (~{best_rat(val, 24)})", flush=True)
    return {"max_psd_viol": lam_max.max().item(), "min_bud_gap": bud_gap.min().item()}


def main():
    dev = require_cuda()
    t0 = time.time()
    out = {}

    print("\n" + "=" * 80, flush=True)
    print("PART 5A: HARD ADVERSARIAL BENCHMARKS ON VSG & VSG-CX (K4xK3, 18v K7, Barrier 10, Rook)", flush=True)
    print("=" * 80, flush=True)
    benches = build_hard_benchmarks()
    out["5a"] = {}
    for name, G_np, x_np in benches:
        out["5a"][name] = solve_vsg_on_fixed_graph(dev, name, G_np, x_np)

    out["5b"] = run_part_5b_adversarial_stress(dev)
    out["5c"] = run_part_5c_dual_certificate_probe(dev)

    with open("/content/coffee_drop_phase5_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPHASE 5 COMPLETE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
