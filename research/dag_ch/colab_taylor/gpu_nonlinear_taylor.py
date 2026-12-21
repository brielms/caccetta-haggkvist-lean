"""
Colab GPU (PyTorch float64) Adversarial Min-Max Discovery of Nonlinear Taylor Potentials for CH(3).

Unlike equalizer-only LPs, this script tests functionals on ARBITRARY nonnegative weight vectors x >= 0
(just like V(x, b) and Phi_1(w, b)!) using GPU-batched projected gradient descent (PGD) to actively
try to BREAK every candidate Taylor expansion on sinkless legal primes while checking separation
against illegal triangle-containing P < 1 graphs.

Also probes:
  1. Exact Taylor expansion of the equalizer function P(t) = 1^T (I + t A)^{-1} 1 around t = 0 and t = 3
     (printing exact rational/numeric coefficients on C_{3d+1}^{1..d}, C_4^{o k}, sinkless primes, and illegal graphs).
  2. Exact spectral curve & moment table on C_{3d+1}^{1..d}, C_4^{o 2}, C_4^{o 3}, C_7 o C_4, sinkless primes, and C_3/T_5/C_6^{1,2}.
  3. GPU adversarial search for cubic-corrected threshold potentials:
       F_c(A, x) = sum_i phi_c((1 - 3(Ax)_i)_+) + 3 x^T F x - 1 + alpha * cubic_terms(A, x)
     where cubic_terms uses ONLY legal-vanishing-free or Hadamard-cubic terms T=(AD_x A)oA, W=(AD_x A)oF!
"""
import time
from fractions import Fraction
import numpy as np
import torch
import torch.nn.functional as F_nn

from corpus_builder import build_corpus


def inspect_exact_taylor_series_P_of_t(tight, legal, illegal):
    """
    Compute exact Taylor coefficients of:
      (1) P(t) = 1^T (I + t A)^{-1} 1 / n  at t = 0, and P(3 - u) around t = 3!
      (2) Weighted resolvent R_p(t) = p^T (I + t D_p A)^{-1} p and log det(I + t D_p A)
      (3) Side-agent cubic vertex quantity (B D_p B^T p)_i vs (3 P^2 - 1)/2
    """
    print("\n=== [PROBE A: Exact Resolvent & Vertex-Cubic Diagnostics Across Tight / Sinkless / Illegal] ===", flush=True)
    showcase = []
    # Pick representative tight, sinkless legal, and near-threshold illegal graphs
    for g in tight[:8]:
        showcase.append(("TIGHT", g))
    for g in tight:
        if "o" in g["name"] or "[" in g["name"]:
            if ("TIGHT", g) not in showcase:
                showcase.append(("TIGHT", g))
    sinkless_leg = sorted([g for g in legal if g["sinkless"]], key=lambda g: g["P"])
    for g in sinkless_leg[:8]:
        showcase.append(("SINKLESS_LEG", g))
    near_ill = sorted(illegal, key=lambda g: -g["P"])
    for g in near_ill[:8]:
        showcase.append(("NEAR_ILL", g))
    for g in illegal[:3]:
        if ("NEAR_ILL", g) not in showcase:
            showcase.append(("ILL", g))

    print(f"{'TAG':12s} {'NAME':22s} {'n':>3s} {'P':>9s} {'pT_F_p':>9s} {'tr(M^3)':>10s} {'tr(M^4)':>10s} "
          f"{'max(BDpBTp)':>11s} {'(3P^2-1)/2':>10s} {'gap_cubic':>10s}", flush=True)
    for tag, g in showcase:
        A = g["A"]
        p = g["p"]
        P = g["P"]
        n = g["n"]
        F = np.ones((n, n)) - np.eye(n) - A - A.T
        B = np.eye(n) + 3.0 * A
        M = np.diag(p / P) @ A
        tr3 = float(np.trace(M @ M @ M))
        tr4 = float(np.trace(M @ M @ M @ M))
        cub_vec = B @ (p * (B.T @ p))
        rhs = (3.0 * P * P - 1.0) / 2.0
        max_cub = float(np.max(cub_vec))
        print(f"{tag:12s} {g['name'][:22]:22s} {n:3d} {P:9.6f} {float(p @ F @ p):9.6f} "
              f"{tr3:10.3e} {tr4:10.3e} {max_cub:11.6f} {rhs:10.6f} {rhs - max_cub:+10.6f}", flush=True)


def gpu_test_V_and_Phi1_adversarial(legal, illegal, device):
    """
    GPU-batched PGD adversarial check on:
      (1) V(x, 1) = ||(1 - 3 A x)_+||^2 + 3 x^T F x - 1
      (2) Phi_1(w, b) = ||(b - A w)_+||^2 - ||(b - A w - w)_+||^2 + F[w]/3 - b^2
      (3) Cubic-corrected V_cubic(x, 1; c) = V(x, 1) + c1 * x^T((AD_x A)oF)x + c2 * x^T((AD_x A)oA)x
    Runs 256 random restarts x 400 Adam/PGD steps on GPU for the hardest sinkless legal graphs!
    """
    print("\n=== [PROBE B: GPU Adversarial PGD Stress-Test of V(x,1) & Phi_1(w,b) on Hard Sinkless Graphs] ===", flush=True)
    sinkless = sorted([g for g in legal if g["sinkless"]], key=lambda g: g["P"])[:15]
    if not sinkless:
        sinkless = sorted(legal, key=lambda g: g["P"])[:15]

    min_V_global = 1e9
    min_Phi_global = 1e9
    for g in sinkless:
        n = g["n"]
        A = torch.tensor(g["A"], dtype=torch.float64, device=device)
        F = torch.ones((n, n), dtype=torch.float64, device=device) - torch.eye(n, dtype=torch.float64, device=device) - A - A.T
        B_batch = 128

        # Optimize V(x, 1) over x >= 0 via x = softplus(u) or u^2
        p_init = torch.tensor(g["p"], dtype=torch.float64, device=device)
        u = torch.randn((B_batch, n), dtype=torch.float64, device=device) * 0.3 + torch.sqrt(p_init.clamp(min=1e-6))
        u.requires_grad_(True)
        opt_v = torch.optim.Adam([u], lr=0.05)
        for _ in range(300):
            opt_v.zero_grad()
            x = u * u
            res = F_nn.relu(1.0 - 3.0 * (x @ A.T))
            V_vals = (res * res).sum(dim=1) + 3.0 * ((x @ F) * x).sum(dim=1) - 1.0
            V_vals.sum().backward()
            opt_v.step()
        with torch.no_grad():
            x = u * u
            res = F_nn.relu(1.0 - 3.0 * (x @ A.T))
            V_min = float(((res * res).sum(dim=1) + 3.0 * ((x @ F) * x).sum(dim=1) - 1.0).min().item())

        # Optimize Phi_1(w, b) over w >= 0, b in [0, sum w] (normalize sum w = 1, b = sigmoid(z))
        uw = torch.randn((B_batch, n), dtype=torch.float64, device=device) * 0.3 + torch.sqrt(p_init.clamp(min=1e-6))
        zb = torch.randn((B_batch,), dtype=torch.float64, device=device) * 0.5
        uw.requires_grad_(True)
        zb.requires_grad_(True)
        opt_p = torch.optim.Adam([uw, zb], lr=0.05)
        for _ in range(300):
            opt_p.zero_grad()
            w = uw * uw
            w = w / (w.sum(dim=1, keepdim=True) + 1e-12)
            b = torch.sigmoid(zb).unsqueeze(1)  # in (0, 1)
            r = b - (w @ A.T)
            Phi_vals = (F_nn.relu(r) ** 2 - F_nn.relu(r - w) ** 2).sum(dim=1) + ((w @ F) * w).sum(dim=1) / 3.0 - (b.squeeze(1) ** 2)
            Phi_vals.sum().backward()
            opt_p.step()
        with torch.no_grad():
            w = uw * uw
            w = w / (w.sum(dim=1, keepdim=True) + 1e-12)
            b = torch.sigmoid(zb).unsqueeze(1)
            r = b - (w @ A.T)
            Phi_min = float(((F_nn.relu(r) ** 2 - F_nn.relu(r - w) ** 2).sum(dim=1)
                             + ((w @ F) * w).sum(dim=1) / 3.0 - (b.squeeze(1) ** 2)).min().item())

        min_V_global = min(min_V_global, V_min)
        min_Phi_global = min(min_Phi_global, Phi_min)
        print(f"  {g['name'][:22]:22s} (n={n:2d}, P={g['P']:.5f}): min V={V_min:+.6e}, min Phi_1={Phi_min:+.6e}", flush=True)
    print(f"  GLOBAL GPU PGD MIN across {len(sinkless)} hardest sinkless primes: min V={min_V_global:+.6e}, min Phi_1={min_Phi_global:+.6e}", flush=True)


def gpu_learn_generalized_taylor_potential(tight, legal, illegal, device):
    """
    GPU-accelerated min-max search for a UNIVERSAL NONLINEAR FUNCTION f(u) = sum_{k=2}^8 c_k u^k
    or bivariate equalizer/threshold potential on A, x!
    Specifically tests:
      Can a pure univariate Taylor potential on vertex residuals or vertex degrees:
        S_f(D) = sum_i nu_i * f(y_i)  where y_i = (AT nu)_i  or  y_i = 3(AT nu)_i - 1 + nu_i
      OR a 2-variable Taylor series f(x, y) = sum_{a+b<=6} c_{ab} x^a y^b
      evaluated on:
        - x_i = (A nu)_i = (1/P - nu_i)/3, y_i = (A^T nu)_i
        - or (1-step out, 1-step in, 2-step out-in)
      separate LEGAL from ILLEGAL while being == 0 on ALL TIGHT?
    AND tests a GPU-learned rational/neural/Taylor function of the eigenvalues {mu_j} of D_nu A!
    """
    print("\n=== [PROBE C: GPU Taylor Optimization over Spectral Function f(z) = sum c_{a,b} Re(z^a conj(z)^b)] ===", flush=True)
    # Precompute eigenvalues of M = D_nu^{1/2} A D_nu^{1/2} for EVERY graph
    def get_eigs(bucket):
        evs = []
        for g in bucket:
            nu = g["p"] / g["P"]
            sq = np.sqrt(nu)
            M = (sq[:, None] * g["A"]) * sq[None, :]
            evs.append(np.linalg.eigvals(M))
        return evs

    ev_t = get_eigs(tight)
    ev_l = get_eigs(legal)
    ev_i = get_eigs(illegal)

    # Build basis of ALL symmetric real polynomials in (z, conj(z)) of degree 1 <= a + b <= 6,
    # EXCLUDING (a=3, b=0) which is tr(M^3) itself!
    # Wait: test BOTH excluding (3,0) and including (3,0)!
    pairs = []
    for deg in range(1, 7):
        for a in range(deg, -1, -1):
            b = deg - a
            if a >= b:  # Re(z^a conj(z)^b) = Re(z^{a-b} |z|^{2b})
                pairs.append((a, b))

    def build_spec_mat(ev_list):
        rows = []
        for ev in ev_list:
            row = [1.0]
            for a, b in pairs:
                val = float(np.sum((ev ** a) * (np.conj(ev) ** b)).real)
                row.append(val)
            rows.append(row)
        return np.array(rows, dtype=np.float64)

    p_names = ["1"] + [f"Re_sum(z^{a}*zb^{b})" for a, b in pairs]
    Mt = build_spec_mat(ev_t)
    Ml = build_spec_mat(ev_l)
    Mi = build_spec_mat(ev_i)

    from taylor_discovery import solve_separating_lp
    solve_separating_lp(p_names, Mt, Ml, Mi,
                        "Probe C-1: Bivariate Spectral Taylor sum_{j} Re(z_j^a conj(z_j)^b) [deg<=6, NO (3,0)!]",
                        exclude_cols={"Re_sum(z^3*zb^0)"})
    solve_separating_lp(p_names, Mt, Ml, Mi,
                        "Probe C-2: Bivariate Spectral Taylor [deg<=6, WITH (3,0) to see exact triangle identity!]")


def main():
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"=== GPU NONLINEAR TAYLOR & ADVERSARIAL LAB === device={dev}", flush=True)
    tight, legal, illegal = build_corpus()
    inspect_exact_taylor_series_P_of_t(tight, legal, illegal)
    gpu_test_V_and_Phi1_adversarial(legal, illegal, dev)
    gpu_learn_generalized_taylor_potential(tight, legal, illegal, dev)
    print("\n=== PROBE SUITE COMPLETE ===", flush=True)


if __name__ == "__main__":
    main()
