"""
Colab L4 GPU Taylor-Coefficient & Quantitative Triangle-Stability Discovery Lab (v2).

Fixes the v1 l1_reg=1e-3 bug (now pure max-margin LP with l1_reg=0 in Pass 1, plus dimensionally
exact (1 - P) and (1 - P)^2 normalized separation!) and adds:
  1. Pure max-margin & sparsified exact rational Taylor LP across all 4 engines (zero false zeros!).
  2. GPU-batched PGD attack on the Quantitative Triangle-Stability Conjecture:
       sup_{A oriented, B p = 1, p > 0} (1 - P)_+^alpha / tr((D_nu A)^3)
     and
       sup_{A oriented, x >= 0} (-V_A(x, 1))_+^alpha / tr((D_x A)^3)
     across alpha in {1, 1.5, 2, 2.5, 3} for n = 9, 15, 21, 30!
  3. Exact Taylor expansion of P(t) = 1^T (I + t A)^{-1} 1 and diagnostic table + GPU PGD check of V & Phi_1.
"""
import time
from fractions import Fraction
import numpy as np
import scipy.optimize as opt
import torch
import torch.nn.functional as F_nn

from corpus_builder import build_corpus
from taylor_discovery import (
    fmt_rat,
    compute_engine1_features,
    compute_engine2_features,
)


def solve_separating_lp_v2(names, X_tight, X_legal, X_illegal, ill_weights, label: str,
                           exclude_cols=None, require_tight_zero: bool = True):
    """
    Exact two-phase LP (ZERO false-zero bug!):
      Phase 1: l1_reg = 0! Maximize margin m subject to:
        X_tight @ c == 0 (or >= 0)
        X_legal @ c >= 0
        X_illegal[i] @ c <= -ill_weights[i] * m   (dimensionally exact!)
        ||c||_1 <= 1
      Phase 2 (if m > 1e-12): Minimize ||c||_1 subject to m >= 0.5 * m_star to extract the
        SPARSEST EXACT RATIONAL TAYLOR COEFFICIENTS!
    """
    keep = [j for j, nm in enumerate(names) if exclude_cols is None or nm not in exclude_cols]
    sub_names = [names[j] for j in keep]
    Xt = X_tight[:, keep]
    Xl = X_legal[:, keep]
    Xi = X_illegal[:, keep]
    w = np.asarray(ill_weights, dtype=np.float64)
    d = len(keep)

    u, s, vt = np.linalg.svd(Xt, full_matrices=True)
    rank_t = int(np.sum(s > 1e-9 * max(1.0, s[0])))
    print(f"\n=== [{label}] d={d}, tight_nullity={d - rank_t} ===", flush=True)

    # Phase 1: pure max margin, l1_reg = 0
    n_var = 2 * d + 1
    obj = np.zeros(n_var)
    obj[2 * d] = -1.0  # maximize m

    A_leg = np.zeros((Xl.shape[0], n_var))
    A_leg[:, :d] = -Xl
    A_leg[:, d:2 * d] = Xl

    A_ill = np.zeros((Xi.shape[0], n_var))
    A_ill[:, :d] = Xi
    A_ill[:, d:2 * d] = -Xi
    A_ill[:, 2 * d] = w

    A_norm = np.zeros((1, n_var))
    A_norm[0, :2 * d] = 1.0

    rows_ub = [A_leg, A_ill, A_norm]
    rhs_ub = [np.zeros(Xl.shape[0]), np.zeros(Xi.shape[0]), np.array([1.0])]

    if require_tight_zero:
        A_eq = np.zeros((Xt.shape[0], n_var))
        A_eq[:, :d] = Xt
        A_eq[:, d:2 * d] = -Xt
        b_eq = np.zeros(Xt.shape[0])
    else:
        A_t = np.zeros((Xt.shape[0], n_var))
        A_t[:, :d] = -Xt
        A_t[:, d:2 * d] = Xt
        rows_ub.append(A_t)
        rhs_ub.append(np.zeros(Xt.shape[0]))
        A_eq, b_eq = None, None

    res = opt.linprog(obj, A_ub=np.vstack(rows_ub), b_ub=np.concatenate(rhs_ub),
                      A_eq=A_eq, b_eq=b_eq, bounds=[(0.0, None)] * (2 * d) + [(0.0, None)], method="highs")
    if not res.success:
        print(f"  Phase 1 failed: {res.message}", flush=True)
        return None
    c = res.x[:d] - res.x[d:2 * d]
    m = float(res.x[2 * d])
    if m <= 1e-12:
        print(f"  INFEASIBLE / ZERO MARGIN (m={m:.3e})", flush=True)
        return None

    # Phase 2: minimize ||c||_1 with margin >= 0.5 * m
    obj2 = np.ones(2 * d)
    rows2 = [np.hstack([-Xl, Xl]), np.hstack([Xi, -Xi])]
    rhs2 = [np.zeros(Xl.shape[0]), -0.5 * m * w]
    if require_tight_zero:
        A_eq2 = np.hstack([Xt, -Xt])
        b_eq2 = np.zeros(Xt.shape[0])
    else:
        rows2.append(np.hstack([-Xt, Xt]))
        rhs2.append(np.zeros(Xt.shape[0]))
        A_eq2, b_eq2 = None, None
    res2 = opt.linprog(obj2, A_ub=np.vstack(rows2), b_ub=np.concatenate(rhs2),
                       A_eq=A_eq2, b_eq=b_eq2, bounds=[(0.0, None)] * (2 * d), method="highs")
    if res2.success:
        c = res2.x[:d] - res2.x[d:2 * d]

    c = c / np.max(np.abs(c))
    max_t = float(np.max(np.abs(Xt @ c)))
    min_l = float(np.min(Xl @ c))
    max_i_ratio = float(np.max((Xi @ c) / w))
    nz = [(sub_names[j], c[j]) for j in range(d) if abs(c[j]) > 1e-5]
    nz.sort(key=lambda t: -abs(t[1]))
    print(f"  FOUND! m_phase1={m:.4e} | terms={len(nz)} | max|TIGHT|={max_t:.2e} | min(LEGAL)={min_l:.4e} | max(ILL/w)={max_i_ratio:.4e}", flush=True)
    for nm, val in nz[:18]:
        print(f"    {val:+11.6f}  ({fmt_rat(val):>12s})  *  {nm}", flush=True)
    return sub_names, c


def gpu_quantitative_triangle_stability(device):
    """
    HUGE GPU PROBE:
    Test our brand-new Quantitative Triangle-Stability Conjecture over CONTINUOUS oriented matrices
    A >= 0, A + A^T <= J - I, diag(A) = 0 on the NVIDIA L4 GPU!
      (1) Equalizer form: maximize (1 - P)_+^alpha / tr((D_nu A)^3)  subject to (I+3A)p = 1, p > 0
      (2) Threshold form: maximize (-V_A(x, 1))_+^alpha / tr((D_x A)^3)  subject to x >= 0, sum x = 1
      (3) Also maximize (-V_A(x, 1))_+^alpha / tr((D_x A)^3) over BINARY-LIKE (sharp sigmoid) matrices!
    """
    print("\n=== [GPU QUANTITATIVE TRIANGLE-STABILITY PROBE: (1 - P)^alpha / tr((D_nu A)^3) & (-V)^alpha / tr((D_x A)^3)] ===", flush=True)

    # First check exact discrete values on C_{3d}^{1..d} and C_{3d-1}^{1..d} for d = 1..20!
    print("  Discrete benchmark C_{3d}^{1..d} (exact):", flush=True)
    for d in [1, 2, 3, 5, 10, 20]:
        n = 3 * d
        P = n / (1.0 + 3.0 * d)
        tr3 = 3.0 * d / (n ** 3)  # wait: count ordered triangles in C_{3d}^{1..d}: only (i, i+d, i+2d)!
        # Wait: in C_{3d}^{1..d}, step sum = 3d with steps in {1..d} -> ONLY (d, d, d)!
        # Each of n=3d starting vertices i has 1 ordered triangle (i, i+d, i+2d) -> tr(A^3) = 3d!
        # So tr((D_nu A)^3) = 3d / (3d)^3 = 1 / (9 d^2)!
        ratio2 = ((1.0 - P) ** 2) / tr3
        print(f"    d={d:2d}, n={n:2d}: 1-P={1-P:.6f}, tr((DnuA)^3)={tr3:.6e}, (1-P)^2/tr3={ratio2:.6f}", flush=True)

    # Now GPU-batched continuous optimization of (-V_A(x, 1))_+^2 / tr((D_x A)^3) AND (-V)^1.5 / tr3 AND (-V)^1 / tr3!
    # Parameterize oriented matrix A (n x n) via skew+magnitude:
    # For each pair i < j: sigmoid(g_ij) in [0, 1] is total edge weight, sigmoid(s_ij) in [0, 1] splits i->j vs j->i?
    # Better: soft-oriented A_ij = exp(u_ij) / (exp(u_ij) + exp(u_ji) + exp(u_gap)) for i != j -> guarantees A_ij >= 0, A_ij + A_ji <= 1!
    for n in [6, 9, 12, 18, 27]:
        B = 64  # parallel GPU restarts
        tri_mask = torch.triu(torch.ones((n, n), dtype=torch.bool, device=device), diagonal=1)
        m = int(tri_mask.sum().item())
        idx_i, idx_j = torch.where(tri_mask)

        # Optimize logits (B, m, 3) -> softmax gives (A_ij, A_ji, F_ij) summing to 1!
        # And weight vector x = softmax(w) (or positive u^2)
        logits = torch.randn((B, m, 3), dtype=torch.float64, device=device) * 0.8
        # Initialize some restarts near C_{3d}^{1..d} if n % 3 == 0!
        if n % 3 == 0:
            d0 = n // 3
            for r in range(B // 4):
                for e_idx in range(m):
                    ii, jj = int(idx_i[e_idx]), int(idx_j[e_idx])
                    diff = (jj - ii) % n
                    if 1 <= diff <= d0:
                        logits[r, e_idx] = torch.tensor([3.0, -3.0, -3.0], dtype=torch.float64, device=device)
                    elif 1 <= (ii - jj) % n <= d0:
                        logits[r, e_idx] = torch.tensor([-3.0, 3.0, -3.0], dtype=torch.float64, device=device)
                    else:
                        logits[r, e_idx] = torch.tensor([-3.0, -3.0, 3.0], dtype=torch.float64, device=device)
                logits[r] += torch.randn((m, 3), dtype=torch.float64, device=device) * 0.3

        w_param = torch.zeros((B, n), dtype=torch.float64, device=device)
        logits.requires_grad_(True)
        w_param.requires_grad_(True)
        optimizer = torch.optim.Adam([logits, w_param], lr=0.06)

        best_ratios = {1.0: 0.0, 1.5: 0.0, 2.0: 0.0, 2.5: 0.0, 3.0: 0.0}
        best_info = {}

        # Target maximizing (-V_A(x, 1))_+^2 / (tr((D_x A)^3) + eps)
        # Note: optimize log((-V)_+^2) - log(tr3) on samples with V < 0!
        for step in range(450):
            optimizer.zero_grad()
            probs = torch.softmax(logits, dim=-1)  # (B, m, 3)
            A = torch.zeros((B, n, n), dtype=torch.float64, device=device)
            A[:, idx_i, idx_j] = probs[:, :, 0]
            A[:, idx_j, idx_i] = probs[:, :, 1]
            F = torch.zeros((B, n, n), dtype=torch.float64, device=device)
            F[:, idx_i, idx_j] = probs[:, :, 2]
            F[:, idx_j, idx_i] = probs[:, :, 2]

            # Equalizer-like or arbitrary x > 0 (sum x = s, let's optimize x = softplus(w) / scale)
            x = torch.softmax(w_param, dim=-1)  # sum x = 1; scale by b later, or let b = 1 and x = softplus?
            # Wait: for V(x, 1) to be < 0 we can use ANY x >= 0! Let x = (u^2) or exp(w) / n
            x = torch.exp(w_param.clamp(-4, 4)) / n

            Ax = torch.bmm(A, x.unsqueeze(-1)).squeeze(-1)
            res = F_nn.relu(1.0 - 3.0 * Ax)
            Fx = torch.bmm(F, x.unsqueeze(-1)).squeeze(-1)
            V = (res * res).sum(dim=-1) + 3.0 * (x * Fx).sum(dim=-1) - 1.0

            # Normalized nu = x / sum(x)
            nu = x / (x.sum(dim=-1, keepdim=True) + 1e-12)
            M = nu.unsqueeze(-1) * A  # D_nu A
            M2 = torch.bmm(M, M)
            tr3 = (M2 * M.transpose(1, 2)).sum(dim=(1, 2)).clamp(min=1e-15)

            # Loss: push V < 0 first, then maximize (-V)^2 / tr3!
            negV = F_nn.relu(-V)
            # Smooth objective: if V >= 0, minimize V; if V < 0, maximize log(negV^2 / tr3)
            loss = torch.where(V > -1e-6, V * 10.0, -torch.log((negV ** 2) / tr3 + 1e-12)).mean()
            loss.backward()
            optimizer.step()

            if step >= 50 and step % 25 == 0:
                with torch.no_grad():
                    mask = V < -1e-6
                    if mask.any():
                        nv_m = (-V[mask])
                        t3_m = tr3[mask]
                        for alpha in best_ratios:
                            vals = (nv_m ** alpha) / t3_m
                            mx, arg = vals.max(dim=0)
                            if float(mx.item()) > best_ratios[alpha]:
                                best_ratios[alpha] = float(mx.item())
                                best_info[alpha] = (float(nv_m[arg].item()), float(t3_m[arg].item()))

        print(f"  n={n:2d} GPU continuous (-V)_+^alpha / tr((D_nu A)^3):", flush=True)
        for alpha in [1.0, 1.5, 2.0, 2.5, 3.0]:
            info = best_info.get(alpha, (0.0, 0.0))
            print(f"    alpha={alpha:.1f}: max={best_ratios[alpha]:12.4f}  (at -V={info[0]:.5f}, tr3={info[1]:.3e})", flush=True)

        # ALSO test EQUALIZER P < 1 directly: B p = 1 => p = solve(I + 3A, 1), maximize (1 - P)_+^2 / tr((D_nu A)^3)!
        logits2 = logits.detach().clone()
        logits2.requires_grad_(True)
        opt2 = torch.optim.Adam([logits2], lr=0.04)
        best_eq = {1.0: 0.0, 1.5: 0.0, 2.0: 0.0, 2.5: 0.0, 3.0: 0.0}
        best_eq_info = {}
        eye = torch.eye(n, dtype=torch.float64, device=device).unsqueeze(0)
        ones = torch.ones((B, n, 1), dtype=torch.float64, device=device)
        for step in range(350):
            opt2.zero_grad()
            probs = torch.softmax(logits2, dim=-1)
            A = torch.zeros((B, n, n), dtype=torch.float64, device=device)
            A[:, idx_i, idx_j] = probs[:, :, 0]
            A[:, idx_j, idx_i] = probs[:, :, 1]
            Bm = eye + 3.0 * A
            p = torch.linalg.solve(Bm, ones).squeeze(-1)
            p_min = p.min(dim=-1).values
            P = p.sum(dim=-1)
            nu = p.clamp(min=1e-9) / p.clamp(min=1e-9).sum(dim=-1, keepdim=True)
            M = nu.unsqueeze(-1) * A
            M2 = torch.bmm(M, M)
            tr3 = (M2 * M.transpose(1, 2)).sum(dim=(1, 2)).clamp(min=1e-15)

            valid = (p_min > 1e-5) & (P < 1.0 - 1e-6)
            pen_pos = F_nn.relu(1e-4 - p_min) * 50.0
            pen_P = F_nn.relu(P - 0.999) * 10.0
            neg_gap = F_nn.relu(1.0 - P)
            loss = torch.where(valid, -torch.log((neg_gap ** 2) / tr3 + 1e-12), pen_pos + pen_P).mean()
            loss.backward()
            opt2.step()

            if step >= 30 and step % 20 == 0:
                with torch.no_grad():
                    if valid.any():
                        ng = (1.0 - P[valid])
                        t3 = tr3[valid]
                        for alpha in best_eq:
                            vals = (ng ** alpha) / t3
                            mx, arg = vals.max(dim=0)
                            if float(mx.item()) > best_eq[alpha]:
                                best_eq[alpha] = float(mx.item())
                                best_eq_info[alpha] = (float(ng[arg].item()), float(t3[arg].item()))
        print(f"  n={n:2d} GPU continuous EQUALIZER (1-P)_+^alpha / tr((D_nu A)^3):", flush=True)
        for alpha in [1.0, 1.5, 2.0, 2.5, 3.0]:
            info = best_eq_info.get(alpha, (0.0, 0.0))
            print(f"    alpha={alpha:.1f}: max={best_eq[alpha]:12.4f}  (at 1-P={info[0]:.5f}, tr3={info[1]:.3e})", flush=True)


def main():
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"=== COLAB L4 GPU TAYLOR DISCOVERY LAB v2 === device={dev}", flush=True)
    tight, legal, illegal = build_corpus()

    w1 = np.array([1.0 - g["P"] for g in illegal], dtype=np.float64)
    w2 = w1 ** 2

    # --- ENGINE 1 (FIXED, l1_reg = 0!) ---
    e1_names, _ = compute_engine1_features(tight[0])
    E1_t = np.array([compute_engine1_features(g)[1] for g in tight])
    E1_l = np.array([compute_engine1_features(g)[1] for g in legal])
    E1_i = np.array([compute_engine1_features(g)[1] for g in illegal])

    solve_separating_lp_v2(
        e1_names, E1_t, E1_l, E1_i, w1,
        "E1B-v2 (w=1-P): Pure Normalized Walk Moments nu^T(ADnu)^k nu + tr((DnuA)^k) [NO k=3!]",
        exclude_cols={nm for nm in e1_names if ("Dp" in nm or "P-" in nm or "P^2" in nm or "^3)" in nm or "pT_" in nm)},
    )
    solve_separating_lp_v2(
        e1_names, E1_t, E1_l, E1_i, w2,
        "E1B-v2 (w=(1-P)^2, tight>=0): Pure Normalized Walk Moments [NO k=3!]",
        exclude_cols={nm for nm in e1_names if ("Dp" in nm or "P-" in nm or "P^2" in nm or "^3)" in nm or "pT_" in nm)},
        require_tight_zero=False,
    )

    # --- ENGINE 2 (FIXED, l1_reg = 0!) ---
    e2_names, _ = compute_engine2_features(tight[0])
    E2_t = np.array([compute_engine2_features(g)[1] for g in tight])
    E2_l = np.array([compute_engine2_features(g)[1] for g in legal])
    E2_i = np.array([compute_engine2_features(g)[1] for g in illegal])

    cheat_cols = {"P", "P2", "pT_Rp_p", "nuT_Rnu_nu", "nu_Rnu_sq"}
    nu_excl = {nm for nm in e2_names if (nm.startswith("p") or "Dp" in nm or "Tp" in nm or "Wp" in nm or "Rp" in nm or nm in cheat_cols or nm.startswith("sum_p"))}
    solve_separating_lp_v2(
        e2_names, E2_t, E2_l, E2_i, w1,
        "E2B-v2 (w=1-P): PURE SCALE-INVARIANT (nu-only) Cubic/Quartic DATG [NO P, NO R!]",
        exclude_cols=nu_excl,
    )
    solve_separating_lp_v2(
        e2_names, E2_t, E2_l, E2_i, w2,
        "E2B-v2 (w=(1-P)^2, tight>=0): PURE SCALE-INVARIANT Cubic/Quartic DATG [NO P, NO R!]",
        exclude_cols=nu_excl, require_tight_zero=False,
    )
    nu_no_had = nu_excl | {nm for nm in e2_names if ("Tnu" in nm or "Wnu" in nm or "Sout" in nm or "Sin" in nm)}
    solve_separating_lp_v2(
        e2_names, E2_t, E2_l, E2_i, w1,
        "E2C-v2 (w=1-P): Pure Noncommutative Words in (nu, A, AT) [NO Hadamard, NO P, NO R!]",
        exclude_cols=nu_no_had,
    )

    # --- ENGINE 3A: Spectral Taylor f(z) = sum c_{a,b} Re(z^a conj(z)^b) (FIXED!) ---
    def get_eigs(bucket):
        evs = []
        for g in bucket:
            nu = g["p"] / g["P"]
            sq = np.sqrt(nu)
            M = (sq[:, None] * g["A"]) * sq[None, :]
            evs.append(np.linalg.eigvals(M))
        return evs

    ev_t, ev_l, ev_i = get_eigs(tight), get_eigs(legal), get_eigs(illegal)
    pairs = [(a, deg - a) for deg in range(1, 8) for a in range(deg, -1, -1) if a >= deg - a]
    p_names = ["1"] + [f"Re_sum(z^{a}*zb^{b})" for a, b in pairs]
    def bmat(evs):
        return np.array([[1.0] + [float(np.sum((ev ** a) * (np.conj(ev) ** b)).real) for a, b in pairs] for ev in evs])
    Mt, Ml, Mi = bmat(ev_t), bmat(ev_l), bmat(ev_i)

    solve_separating_lp_v2(p_names, Mt, Ml, Mi, w2,
                           "E3A-v2 (w=(1-P)^2): Bivariate Spectral Taylor deg<=7 [NO (3,0)!]",
                           exclude_cols={"Re_sum(z^3*zb^0)"})
    solve_separating_lp_v2(p_names, Mt, Ml, Mi, w2,
                           "E3A-v2 (w=(1-P)^2, tight>=0): Bivariate Spectral Taylor deg<=7 [NO (3,0)!]",
                           exclude_cols={"Re_sum(z^3*zb^0)"}, require_tight_zero=False)

    # --- GPU QUANTITATIVE TRIANGLE-STABILITY PROBE ---
    gpu_quantitative_triangle_stability(dev)

    # --- DIAGNOSTICS & V / Phi_1 ADVERSARIAL CHECK ---
    from gpu_nonlinear_taylor import inspect_exact_taylor_series_P_of_t, gpu_test_V_and_Phi1_adversarial
    inspect_exact_taylor_series_P_of_t(tight, legal, illegal)
    gpu_test_V_and_Phi1_adversarial(legal, illegal, dev)

    print("\n=== LAB v2 COMPLETE ===", flush=True)


if __name__ == "__main__":
    main()
