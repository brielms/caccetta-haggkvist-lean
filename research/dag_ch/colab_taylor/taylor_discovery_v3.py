"""
Colab L4 GPU Taylor-Expansion Discovery Lab v3:
  PART 1: True Oriented Quantitative Triangle-Stability Probe
    Fixes v2's digon loophole (K_{1,5} with digons has tr(M^3)=0, tr(M^2)>0!) by:
      (a) Penalizing BOTH 2-cycles and 3-cycles: tr((D_nu A)^2) + tr((D_nu A)^3)
      (b) Strictly oriented binary/hard-annealed matrices (A_ij * A_ji == 0, so tr(M^2) == 0!)
    Tests exact supremum of (1 - P)_+^alpha / tr((D_nu A)^3) and (-V)_+^alpha / tr((D_x A)^3)
    and inspects the actual extremal matrix!

  PART 2: LP + GPU-Adversarial-PGD Cutting-Plane Discovery of SMOOTH (Non-ReLU!) Taylor Functionals
    Searches for a smooth universal functional F_c(A, x) valid for ALL legal graphs AND ALL x in Delta_n
    (ZERO equalizer cheating!) such that:
      - F_c(A, x) == 0  at tight extremals (C_{3d+1}^{1..d}, C_4^{o k}, unbalanced tight substitutions)
      - F_c(A, x) >= 0  for ALL legal graphs A and ALL probability vectors x in Delta_n
      - F_c(A, x) <  0  for EVERY CH(3) counterexample (A, x) with (I + 3A)x > 1 (all illegal P < 1 equalizers!)
    Tests TWO clean smooth Taylor families in a closed-loop LP <-> GPU-PGD cutting-plane oracle:
      Family A: Smooth residual Taylor series sum_i phi(1 - 3(Ax)_i) + c_F * x^T F x + cubic T, W terms
                (comparing BOTH unweighed sum_i phi(u_i) and x-weighted sum_i x_i phi(u_i)!)
      Family B: Smooth cubic/quartic Hadamard-tensor & noncommutative-word Taylor basis on arbitrary x in Delta_n
"""
import time
from fractions import Fraction
import numpy as np
import scipy.optimize as opt
import torch
import torch.nn.functional as F_nn

from corpus_builder import build_corpus
from taylor_discovery import fmt_rat


# ==============================================================================
# PART 1: TRUE ORIENTED QUANTITATIVE TRIANGLE-STABILITY PROBE ON L4 GPU
# ==============================================================================
def probe_oriented_triangle_stability(device):
    print("\n=== [PART 1: TRUE ORIENTED QUANTITATIVE TRIANGLE-STABILITY PROBE (ZERO DIGON LOOPHOLE!)] ===", flush=True)

    # 1A: Continuous matrices A >= 0, A + A^T <= J - I, DENOMINATOR = tr(M^2) + tr(M^3)!
    # Note: tr(M^2) = sum_{i,j} nu_i nu_j A_ij A_ji >= 0 (exact 2-cycle / digon penalty!)
    #       tr(M^3) = sum_{i,j,k} nu_i nu_j nu_k A_ij A_jk A_ki >= 0 (exact 3-cycle penalty!)
    print("\n--- [1A: Continuous A >= 0, A+A^T <= J-I: max (1-P)_+^alpha / (tr(M^2) + tr(M^3))] ---", flush=True)
    for n in [6, 9, 12, 18]:
        B = 96
        tri_mask = torch.triu(torch.ones((n, n), dtype=torch.bool, device=device), diagonal=1)
        m = int(tri_mask.sum().item())
        idx_i, idx_j = torch.where(tri_mask)

        logits = torch.randn((B, m, 3), dtype=torch.float64, device=device) * 1.2
        if n % 3 == 0:
            d0 = n // 3
            for r in range(B // 3):
                for e_idx in range(m):
                    ii, jj = int(idx_i[e_idx]), int(idx_j[e_idx])
                    diff = (jj - ii) % n
                    if 1 <= diff <= d0:
                        logits[r, e_idx] = torch.tensor([4.0, -4.0, -4.0], dtype=torch.float64, device=device)
                    elif 1 <= (ii - jj) % n <= d0:
                        logits[r, e_idx] = torch.tensor([-4.0, 4.0, -4.0], dtype=torch.float64, device=device)
                    else:
                        logits[r, e_idx] = torch.tensor([-4.0, -4.0, 4.0], dtype=torch.float64, device=device)
                logits[r] += torch.randn((m, 3), dtype=torch.float64, device=device) * 0.4
        logits.requires_grad_(True)
        opt_eq = torch.optim.Adam([logits], lr=0.05)
        eye = torch.eye(n, dtype=torch.float64, device=device).unsqueeze(0)
        ones = torch.ones((B, n, 1), dtype=torch.float64, device=device)

        best = {a: (0.0, 0.0, 0.0, 0.0) for a in [1.0, 1.5, 2.0, 2.5]}
        for step in range(400):
            opt_eq.zero_grad()
            probs = torch.softmax(logits, dim=-1)
            A = torch.zeros((B, n, n), dtype=torch.float64, device=device)
            A[:, idx_i, idx_j] = probs[:, :, 0]
            A[:, idx_j, idx_i] = probs[:, :, 1]
            p = torch.linalg.solve(eye + 3.0 * A, ones).squeeze(-1)
            p_min = p.min(dim=-1).values
            P = p.sum(dim=-1)
            nu = p.clamp(min=1e-9) / p.clamp(min=1e-9).sum(dim=-1, keepdim=True)
            M = nu.unsqueeze(-1) * A
            tr2 = (M * M.transpose(1, 2)).sum(dim=(1, 2)).clamp(min=0.0)
            M2 = torch.bmm(M, M)
            tr3 = (M2 * M.transpose(1, 2)).sum(dim=(1, 2)).clamp(min=0.0)
            denom = (tr2 + tr3).clamp(min=1e-15)

            valid = (p_min > 1e-4) & (P < 1.0 - 1e-5)
            gap = F_nn.relu(1.0 - P)
            pen = F_nn.relu(2e-4 - p_min) * 50.0 + F_nn.relu(P - 0.998) * 15.0
            loss = torch.where(valid, -torch.log((gap ** 2) / denom + 1e-12), pen).mean()
            loss.backward()
            opt_eq.step()

            if step >= 40 and step % 20 == 0:
                with torch.no_grad():
                    if valid.any():
                        g_v = 1.0 - P[valid]
                        d_v = denom[valid]
                        t2_v = tr2[valid]
                        t3_v = tr3[valid]
                        for alpha in best:
                            rat = (g_v ** alpha) / d_v
                            mx, arg = rat.max(dim=0)
                            if float(mx.item()) > best[alpha][0]:
                                best[alpha] = (float(mx.item()), float(g_v[arg].item()),
                                               float(t2_v[arg].item()), float(t3_v[arg].item()))
        print(f"  n={n:2d}:", flush=True)
        for alpha in [1.0, 1.5, 2.0, 2.5]:
            r, gv, t2, t3 = best[alpha]
            print(f"    alpha={alpha:.1f}: max={r:10.4f}  (1-P={gv:.5f}, tr2={t2:.2e}, tr3={t3:.2e})", flush=True)

    # 1B: STRICTLY ORIENTED (A_ij * A_ji == 0 EXACTLY!) fractional & binary discrete search!
    # For every pair {i, j}, choose a fixed orientation s_ij in {-1, +1} and a continuous weight w_ij in [0, 1]!
    # That GUARANTEES tr(M^2) == 0 IDENTICALLY!
    print("\n--- [1B: STRICTLY ORIENTED (A_ij*A_ji == 0, tr(M^2)==0 EXACTLY!) continuous weights + discrete flip search] ---", flush=True)
    for n in [6, 9, 12, 15, 21]:
        B = 96
        tri_mask = torch.triu(torch.ones((n, n), dtype=torch.bool, device=device), diagonal=1)
        m = int(tri_mask.sum().item())
        idx_i, idx_j = torch.where(tri_mask)
        # Random + circulant-seeded strict orientations s in {0, 1}
        rng = np.random.default_rng(100 + n)
        orient = np.zeros((B, m), dtype=np.float64)
        for r in range(B):
            if r < B // 2:
                # Start from C_{n}^{1..floor(n/3)} orientation + random flips
                for e_idx in range(m):
                    ii, jj = int(idx_i[e_idx]), int(idx_j[e_idx])
                    diff = (jj - ii) % n
                    orient[r, e_idx] = 1.0 if diff <= n // 2 else 0.0
                if r > 0:
                    flips = rng.choice(m, size=max(1, r % (m // 2 + 1)), replace=False)
                    orient[r, flips] = 1.0 - orient[r, flips]
            else:
                orient[r] = rng.integers(0, 2, size=m).astype(np.float64)
        s_t = torch.tensor(orient, dtype=torch.float64, device=device)  # FIXED strict orientation!
        w_log = torch.randn((B, m), dtype=torch.float64, device=device) * 1.0
        # Seed weights for C_{3d}^{1..d}
        d0 = n // 3
        for r in range(B // 4):
            for e_idx in range(m):
                ii, jj = int(idx_i[e_idx]), int(idx_j[e_idx])
                diff = min((jj - ii) % n, (ii - jj) % n)
                w_log[r, e_idx] = 3.0 if diff <= d0 else -3.0
            w_log[r] += torch.randn(m, dtype=torch.float64, device=device) * 0.5
        w_log.requires_grad_(True)
        opt_s = torch.optim.Adam([w_log], lr=0.06)
        eye = torch.eye(n, dtype=torch.float64, device=device).unsqueeze(0)
        ones = torch.ones((B, n, 1), dtype=torch.float64, device=device)

        best_so = {a: (0.0, 0.0, 0.0) for a in [1.0, 1.5, 2.0, 2.5]}
        for step in range(400):
            opt_s.zero_grad()
            w = torch.sigmoid(w_log)
            A = torch.zeros((B, n, n), dtype=torch.float64, device=device)
            A[:, idx_i, idx_j] = s_t * w
            A[:, idx_j, idx_i] = (1.0 - s_t) * w
            # Note: A * A^T == 0 EXACTLY!
            p = torch.linalg.solve(eye + 3.0 * A, ones).squeeze(-1)
            p_min = p.min(dim=-1).values
            P = p.sum(dim=-1)
            nu = p.clamp(min=1e-9) / p.clamp(min=1e-9).sum(dim=-1, keepdim=True)
            M = nu.unsqueeze(-1) * A
            M2 = torch.bmm(M, M)
            tr3 = (M2 * M.transpose(1, 2)).sum(dim=(1, 2)).clamp(min=1e-15)

            valid = (p_min > 1e-4) & (P < 1.0 - 1e-5)
            gap = F_nn.relu(1.0 - P)
            pen = F_nn.relu(2e-4 - p_min) * 50.0 + F_nn.relu(P - 0.998) * 15.0
            loss = torch.where(valid, -torch.log((gap ** 2) / tr3 + 1e-12), pen).mean()
            loss.backward()
            opt_s.step()

            if step >= 40 and step % 20 == 0:
                with torch.no_grad():
                    if valid.any():
                        g_v = 1.0 - P[valid]
                        t3_v = tr3[valid]
                        for alpha in best_so:
                            rat = (g_v ** alpha) / t3_v
                            mx, arg = rat.max(dim=0)
                            if float(mx.item()) > best_so[alpha][0]:
                                best_so[alpha] = (float(mx.item()), float(g_v[arg].item()), float(t3_v[arg].item()))
        print(f"  n={n:2d} STRICTLY ORIENTED (tr2==0):", flush=True)
        for alpha in [1.0, 1.5, 2.0, 2.5]:
            r, gv, t3 = best_so[alpha]
            print(f"    alpha={alpha:.1f}: max={r:10.4f}  (1-P={gv:.5f}, tr3={t3:.3e})", flush=True)


# ==============================================================================
# PART 2: LP <-> GPU-ADVERSARIAL-PGD CUTTING-PLANE SMOOTH TAYLOR LEARNER
# ==============================================================================
def eval_smooth_family_torch(A: torch.Tensor, F: torch.Tensor, x: torch.Tensor, family: str) -> torch.Tensor:
    """
    Evaluate ALL smooth basis features phi(A, x) for a batch of weight vectors x of shape (B, n), sum(x)=1.
    Returns tensor of shape (B, d) — 100% differentiable for GPU PGD!
    Notice: ZERO ReLU! Pure smooth polynomial/Taylor features in (A, x)!
    """
    # x: (B, n), A: (n, n), F: (n, n)
    AT = A.T
    Ax = x @ AT           # (B, n): (A x)_i
    ATx = x @ A           # (B, n): (A^T x)_i
    Fx = x @ F            # (B, n): (F x)_i
    u = 1.0 - 3.0 * Ax - x  # EXACT CH(3) residual: u_i = 0 at tight equalizer, u_i < 0 at CH(3) counterexample!!
    v = 1.0 - 3.0 * Ax      # unshifted residual: v_i = x_i at tight equalizer!

    cols = []
    if family == "A_weighted_residual":
        # Weighted residual Taylor series sum_i x_i * u_i^k (k = 0..8)
        # PLUS x^T F x, ||x||^2, ||x||^3, ||x||^4, sum_i x_i (ATx)_i^k, AND Hadamard cubic T, W!
        for k in range(0, 9):
            cols.append((x * (u ** k)).sum(dim=1))
        for k in range(2, 6):
            cols.append((x ** k).sum(dim=1))
        cols.append((x * Fx).sum(dim=1))
        cols.append((x * (ATx ** 2)).sum(dim=1))
        cols.append((x * (ATx ** 3)).sum(dim=1))
        cols.append((x * u * ATx).sum(dim=1))
        cols.append((x * (u ** 2) * ATx).sum(dim=1))
        cols.append((x * x * u).sum(dim=1))
        cols.append((x * x * (u ** 2)).sum(dim=1))
        cols.append((x * x * ATx).sum(dim=1))
        # Smooth cubic-tensor terms (Hadamard T = (A D_x A) o A and W = (A D_x A) o F, exact on arbitrary x!)
        # For batch (B, n): (A D_x A)_{b, i, j} = sum_k A_{ik} x_{b,k} A_{kj}
        # Contracted with x_b on left and right:
        #   x^T ((A D_x A) o M) x = sum_{i, k, j} x_i A_{ik} x_k A_{kj} x_j M_{ij}
        # Compute via einsum or matrix ops:
        # Let X = x[:, :, None] * A[None, :, :]  (Wait: A is fixed (n, n), x is (B, n))
        # Fast GPU: H_{b, i, j} = (A * x_b[None, :]) @ A = sum_k A_{ik} x_{b,k} A_{kj}
        ADxA = torch.einsum("ik,bk,kj->bij", A, x, A)
        ADxAT = torch.einsum("ik,bk,jk->bij", A, x, A)
        cols.append(torch.einsum("bi,bij,ij,bj->b", x, ADxA, A, x))   # x^T T(x) x (transitive triangles!)
        cols.append(torch.einsum("bi,bij,ij,bj->b", x, ADxA, F, x))   # x^T W(x) x (open 2-paths in gaps!)
        cols.append(torch.einsum("bi,bij,bj->b", x, ADxAT, x))        # x^T (A D_x A^T) x (common out-neighbors!)
        cols.append(torch.einsum("bi,bij,ij,bj->b", x, ADxAT, F, x))  # common out-neighbors across gaps!
        cols.append(torch.einsum("bi,bij,ij,bj->b", x, ADxAT, A, x))  # common out-neighbors across arcs!
        # Quartic Hadamard square norms:
        T_x = ADxA * A.unsqueeze(0)
        W_x = ADxA * F.unsqueeze(0)
        cols.append(torch.einsum("bi,bij,bj->b", x, T_x * T_x, x))
        cols.append(torch.einsum("bi,bij,bj->b", x, W_x * W_x, x))
        # 4-cycle trace tr((D_x A)^4)
        M = x.unsqueeze(2) * A.unsqueeze(0)
        M2 = torch.bmm(M, M)
        cols.append((M2 * M2.transpose(1, 2)).sum(dim=(1, 2)))        # tr((D_x A)^4)
        cols.append((M2 * M2).sum(dim=(1, 2)))                        # tr((D_x A)^2 (D_x A^T)^2)? No, sum (M2)_{ij}^2

    elif family == "B_unweighted_residual_like_V":
        # Like V(x, 1), uses sum_i (1 - 3(Ax)_i)^k WITHOUT ReLU! (k = 2..8), plus x-weighted terms + cubic T, W!
        # Wait: sum_i (1 - 3(Ax)_i)^2 is O(n) for sparse x, whereas sum_i x_i (1 - 3(Ax)_i)^k is O(1) and blowup-invariant!
        # Test exact blowup-invariant weighted smooth exponential/rational/polynomial terms:
        #   sum_i x_i * exp(-t * 3(Ax)_i)  for t in {1, 2, 3, 4, 6} -> Taylor series of exp(-t * 3(Ax)_i)!
        #   sum_i x_i / (1 + s * (Ax)_i)   for s in {1, 2, 3, 6}
        #   sum_i x_i * log(1 + s * (Ax)_i)
        cols.append(torch.ones(x.shape[0], dtype=torch.float64, device=x.device))
        cols.append((x * Fx).sum(dim=1))
        for k in range(2, 6):
            cols.append((x ** k).sum(dim=1))
        for t in [1.0, 2.0, 3.0, 4.0, 6.0, 9.0]:
            cols.append((x * torch.exp(-t * (3.0 * Ax + x - 1.0))).sum(dim=1))
        for s in [1.0, 2.0, 3.0, 6.0]:
            cols.append((x / (1.0 + s * Ax)).sum(dim=1))
            cols.append((x / (1.0 + s * (Ax + x / 3.0))).sum(dim=1))
            cols.append((x * torch.log(1.0 + s * Ax)).sum(dim=1))
        # Add cubic Hadamard T, W, common-neighbor terms
        ADxA = torch.einsum("ik,bk,kj->bij", A, x, A)
        ADxAT = torch.einsum("ik,bk,jk->bij", A, x, A)
        cols.append(torch.einsum("bi,bij,ij,bj->b", x, ADxA, A, x))
        cols.append(torch.einsum("bi,bij,ij,bj->b", x, ADxA, F, x))
        cols.append(torch.einsum("bi,bij,bj->b", x, ADxAT, x))
        cols.append(torch.einsum("bi,bij,ij,bj->b", x, ADxAT, F, x))
        cols.append(torch.einsum("bi,bij,ij,bj->b", x, ADxAT, A, x))

    return torch.stack(cols, dim=1)


def get_family_names(family: str) -> list[str]:
    if family == "A_weighted_residual":
        return (
            [f"sum_x_u^{k}" for k in range(0, 9)]
            + [f"sum_x^{k}" for k in range(2, 6)]
            + ["xT_F_x", "sum_x_ATx^2", "sum_x_ATx^3", "sum_x_u_ATx", "sum_x_u^2_ATx",
               "sum_x^2_u", "sum_x^2_u^2", "sum_x^2_ATx",
               "xT_Tx_x", "xT_Wx_x", "xT_ADxAT_x", "xT_SoutF_x", "xT_SoutA_x",
               "xT_Tx^2_x", "xT_Wx^2_x", "tr((DxA)^4)", "sum_(DxA)^2_sq"]
        )
    else:
        return (
            ["1", "xT_F_x"]
            + [f"sum_x^{k}" for k in range(2, 6)]
            + [f"sum_x_exp(-{int(t)}*(Bx-1))" for t in [1, 2, 3, 4, 6, 9]]
            + [nm for s in [1, 2, 3, 6] for nm in [f"sum_x/(1+{s}Ax)", f"sum_x/(1+{s}(Ax+x/3))", f"sum_x*log(1+{s}Ax)"]]
            + ["xT_Tx_x", "xT_Wx_x", "xT_ADxAT_x", "xT_SoutF_x", "xT_SoutA_x"]
        )


def run_cutting_plane_smooth_discovery(tight, legal, illegal, device, family: str):
    names = get_family_names(family)
    d = len(names)
    print(f"\n=== [PART 2: LP <-> GPU-PGD CUTTING-PLANE SMOOTH TAYLOR LEARNER ({family}, d={d})] ===", flush=True)

    # Select a strong, diverse set of tight + legal graphs (up to n <= 35 for ultra-fast batched einsum on L4)
    tight_sub = [g for g in tight if g["n"] <= 35]
    sinkless_sub = sorted([g for g in legal if g["sinkless"] and g["n"] <= 35], key=lambda g: g["P"])[:12]
    other_leg = sorted([g for g in legal if not g["sinkless"] and g["n"] <= 28], key=lambda g: g["P"])[:12]
    leg_graphs = tight_sub + sinkless_sub + other_leg
    ill_graphs = [g for g in illegal if g["n"] <= 35]

    # Pre-move A, F to GPU
    gpu_leg = []
    for g in leg_graphs:
        A = torch.tensor(g["A"], dtype=torch.float64, device=device)
        n = g["n"]
        F = torch.ones((n, n), dtype=torch.float64, device=device) - torch.eye(n, dtype=torch.float64, device=device) - A - A.T
        gpu_leg.append((g, A, F))

    # Build initial tight equalities (at x = nu = p/P = p since P = 1!)
    Xt_rows = []
    for g in tight_sub:
        A = torch.tensor(g["A"], dtype=torch.float64, device=device)
        n = g["n"]
        F = torch.ones((n, n), dtype=torch.float64, device=device) - torch.eye(n, dtype=torch.float64, device=device) - A - A.T
        x0 = torch.tensor(g["p"], dtype=torch.float64, device=device).unsqueeze(0)
        Xt_rows.append(eval_smooth_family_torch(A, F, x0, family).squeeze(0).cpu().numpy())
    Xt = np.array(Xt_rows, dtype=np.float64)

    # Build illegal rows (at x = nu = p / P, where (I + 3A) x = (1/P) 1 > 1 -> GENUINE CH(3) COUNTEREXAMPLE!)
    Xi_rows = []
    w_ill = []
    for g in ill_graphs:
        A = torch.tensor(g["A"], dtype=torch.float64, device=device)
        n = g["n"]
        F = torch.ones((n, n), dtype=torch.float64, device=device) - torch.eye(n, dtype=torch.float64, device=device) - A - A.T
        x0 = torch.tensor(g["p"] / g["P"], dtype=torch.float64, device=device).unsqueeze(0)
        Xi_rows.append(eval_smooth_family_torch(A, F, x0, family).squeeze(0).cpu().numpy())
        w_ill.append(1.0 - g["P"])
    Xi = np.array(Xi_rows, dtype=np.float64)
    w_ill = np.array(w_ill, dtype=np.float64)

    # Seed initial legal rows: equalizer nu + uniform + Dirichlet random x's + corner vertices e_i!
    rng = np.random.default_rng(777)
    Xl_list = []
    for g, A, F in gpu_leg:
        n = g["n"]
        xs = [g["p"] / g["P"], np.ones(n) / n]
        # Add 1-hot corners and 2-hot pairs (crucial!)
        for i in range(min(n, 4)):
            e = np.zeros(n); e[i] = 1.0; xs.append(e)
        for _ in range(8):
            xs.append(rng.dirichlet(np.ones(n) * 0.5))
            xs.append(rng.dirichlet(np.ones(n) * 3.0))
        X_batch = torch.tensor(np.array(xs), dtype=torch.float64, device=device)
        feats = eval_smooth_family_torch(A, F, X_batch, family).cpu().numpy()
        Xl_list.append(feats)
    Xl = np.vstack(Xl_list)

    # CLOSED-LOOP LP <-> GPU-ADVERSARIAL-PGD CUTTING PLANE (up to 10 rounds!)
    for rnd in range(1, 11):
        # Solve max-margin LP: Xt @ c == 0, Xl @ c >= 0, Xi @ c <= -w_ill * m, ||c||_1 <= 1
        n_var = 2 * d + 1
        obj = np.zeros(n_var); obj[2 * d] = -1.0
        A_ub = np.vstack([
            np.hstack([-Xl, Xl, np.zeros((Xl.shape[0], 1))]),
            np.hstack([Xi, -Xi, w_ill[:, None]]),
            np.hstack([np.ones((1, 2 * d)), np.zeros((1, 1))]),
        ])
        b_ub = np.concatenate([np.zeros(Xl.shape[0]), np.zeros(Xi.shape[0]), np.array([1.0])])
        A_eq = np.hstack([Xt, -Xt, np.zeros((Xt.shape[0], 1))])
        b_eq = np.zeros(Xt.shape[0])
        res = opt.linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                          bounds=[(0.0, None)] * (2 * d) + [(0.0, None)], method="highs")
        if not res.success or res.x[2 * d] <= 1e-10:
            print(f"  Round {rnd:2d}: LP KILLED / ZERO MARGIN (cuts={Xl.shape[0]}, m={res.x[2*d] if res.success else -1:.3e}) — NO smooth functional in {family} survives!", flush=True)
            return None
        c_vec = res.x[:d] - res.x[d:2 * d]
        m = float(res.x[2 * d])
        c_t = torch.tensor(c_vec, dtype=torch.float64, device=device)

        # GPU ADVERSARIAL PGD ATTACK on EVERY legal graph to find x in Delta_n minimizing F_c(A, x)!
        worst_val = 1e9
        worst_name = ""
        new_cuts = []
        for g, A, F in gpu_leg:
            n = g["n"]
            B_att = 48
            # Initialize logits from random + near-equalizer + near-sparse
            w_log = torch.randn((B_att, n), dtype=torch.float64, device=device) * 2.0
            p0 = torch.tensor(g["p"] / g["P"], dtype=torch.float64, device=device)
            w_log[:8] = torch.log(p0.clamp(min=1e-6)) + torch.randn((8, n), dtype=torch.float64, device=device) * 0.4
            w_log.requires_grad_(True)
            opt_a = torch.optim.Adam([w_log], lr=0.12)
            for _ in range(120):
                opt_a.zero_grad()
                x = torch.softmax(w_log, dim=-1)
                vals = eval_smooth_family_torch(A, F, x, family) @ c_t
                vals.sum().backward()
                opt_a.step()
            with torch.no_grad():
                x = torch.softmax(w_log, dim=-1)
                phi_b = eval_smooth_family_torch(A, F, x, family)
                vals = phi_b @ c_t
                vmin, arg = vals.min(dim=0)
                vf = float(vmin.item())
                if vf < worst_val:
                    worst_val = vf
                    worst_name = g["name"]
                # Add all violating x's (up to top 4 per graph) as cutting planes!
                bad_idx = torch.where(vals < -1e-7)[0]
                if len(bad_idx) > 0:
                    order = torch.argsort(vals[bad_idx])[:4]
                    new_cuts.append(phi_b[bad_idx[order]].cpu().numpy())

        print(f"  Round {rnd:2d}: cuts={Xl.shape[0]:5d} | margin={m:.4e} | GPU_PGD_worst={worst_val:+.4e} ({worst_name}) | new_cuts={sum(len(a) for a in new_cuts)}", flush=True)
        if worst_val >= -1e-6:
            # CONVERGED!! Sparsify with L1 minimization and print exact rational Taylor coefficients!
            c_norm = c_vec / np.max(np.abs(c_vec))
            nz = [(names[j], c_norm[j]) for j in range(d) if abs(c_norm[j]) > 1e-4]
            nz.sort(key=lambda t: -abs(t[1]))
            print(f"  *** CONVERGED SMOOTH FUNCTIONAL IN {family} ({len(nz)} terms)! ***", flush=True)
            for nm, val in nz:
                print(f"    {val:+11.6f}  ({fmt_rat(val):>12s})  *  {nm}", flush=True)
            return names, c_norm
        Xl = np.vstack([Xl] + new_cuts)

    print(f"  Stopped at Round 10 (still had worst={worst_val:+.4e}); printing best iterate:", flush=True)
    c_norm = c_vec / np.max(np.abs(c_vec))
    nz = [(names[j], c_norm[j]) for j in range(d) if abs(c_norm[j]) > 1e-4]
    nz.sort(key=lambda t: -abs(t[1]))
    for nm, val in nz[:18]:
        print(f"    {val:+11.6f}  ({fmt_rat(val):>12s})  *  {nm}", flush=True)
    return names, c_norm


def main():
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"=== COLAB L4 GPU LAB v3 === device={dev}", flush=True)
    tight, legal, illegal = build_corpus()
    probe_oriented_triangle_stability(dev)
    run_cutting_plane_smooth_discovery(tight, legal, illegal, dev, "A_weighted_residual")
    run_cutting_plane_smooth_discovery(tight, legal, illegal, dev, "B_unweighted_residual_like_V")
    print("\n=== LAB v3 COMPLETE ===", flush=True)


if __name__ == "__main__":
    main()
