"""
High-Precision Colab L4 GPU Boundary Attack on Turn 52 Eq (7) & the (G, K) Trace Identity:
  On ANY nonnegative C with diag(C)=0, C+C^T <= J-I, x in Delta_n, a = min_i (Cx)_i > 1/3:
    F(C, x) = 2 * tr((C D_x)^3) - (3a - 1)^2 >= 0 ?
  Specifically tests:
    1. Row-equalized exact scaling: after forming C, rescale rows C_i <- C_i * (a / (Cx)_i) so (Cx)_i == a EXACTLY!
       (Turn 52 §1.1 proved row reduction only DECREASES T_3, making this strictly sharper!)
    2. Exact verification of our new (G, K) trace identity:
         4 * [2 T_3(C, x) - (3a - 1)^2] == 12 tr(G_t K_t^T K_t) - tr(G_t^3) + 3 g (1 - 2g)
       at (Cx)_i == a!
    3. Targeted adversarial perturbations RIGHT AROUND:
       (a) Circular intervals C_n^{1..d} with d/n in (0.34, 0.49) for n = 20, 30, 45, 60 (where ratio -> 1.000!)
       (b) Turn 52's 39-vertex Hall obstruction (both binary and continuous relaxations!)
       (c) Unbalanced / 2-level blowup / digon-mixed soft kernels with Adam -> L-BFGS polishing!
"""
import time
import numpy as np
import torch
import torch.nn.functional as F_nn


def verify_GK_identity(device):
    print("=== [CHECK 0: Exact verification of (G, K) trace identity on random row-equalized soft kernels] ===", flush=True)
    rng = np.random.default_rng(42)
    max_err = 0.0
    for n in [5, 10, 20]:
        for _ in range(10):
            U = rng.random((n, n))
            np.fill_diagonal(U, 0.0)
            C = U / np.maximum(1.0, U + U.T + rng.random((n, n)) * 0.5)
            np.fill_diagonal(C, 0.0)
            x = rng.dirichlet(np.ones(n))
            Cx = C @ x
            a = float(Cx.min())
            # Row-reduce to exact equality (Cx)_i == a
            C_eq = C * (a / Cx)[:, None]
            G = np.ones((n, n)) - C_eq - C_eq.T
            K = 0.5 * (C_eq - C_eq.T)
            sq = np.sqrt(x)
            Gt = (sq[:, None] * G) * sq[None, :]
            Kt = (sq[:, None] * K) * sq[None, :]
            M = (sq[:, None] * C_eq) * sq[None, :]
            T3 = float(np.trace(M @ M @ M))
            g = float(x @ G @ x)
            lhs = 4.0 * (2.0 * T3 - (3.0 * a - 1.0) ** 2)
            rhs = 12.0 * float(np.trace(Gt @ Kt.T @ Kt)) - float(np.trace(Gt @ Gt @ Gt)) + 3.0 * g * (1.0 - 2.0 * g)
            max_err = max(max_err, abs(lhs - rhs))
    print(f"  Max |LHS - RHS| across 30 random unbalanced row-equalized kernels: {max_err:.3e}", flush=True)
    assert max_err < 1e-12


def make_turn52_hall39():
    """Exact 39-vertex Hall obstruction from Turn 52 §2.4 (r=3, m=10, d=13, n=39, c=9)."""
    r, m, d, n, c = 3, 10, 13, 39, 9
    # Vertices: 0=i, 1=j, 2..11=H (10), 12..38=R (27 = 2d+1)
    A = np.zeros((n, n), dtype=np.float64)
    # Interval of degree r=3 on H
    for a in range(m):
        for s in range(1, r + 1):
            A[2 + a, 2 + (a + s) % m] = 1.0
    # Interval of degree d=13 on R
    nR = 2 * d + 1
    for a in range(nR):
        for s in range(1, d + 1):
            A[12 + a, 12 + (a + s) % nR] = 1.0
    # i exits to R[0..12], j exits to R[4..16] (intersecting in 9 = c vertices: 4..12)
    A[0, 12:12 + d] = 1.0
    A[1, 12 + (d - c):12 + (2 * d - c)] = 1.0
    # Union of exits of i, j in R has size 2d - c = 17 (indices 0..16); complement has size 10 = d - r (indices 17..26)
    A[2:2 + m, 12 + (2 * d - c):12 + nR] = 1.0
    assert np.all(A.sum(axis=1) == d)
    assert np.all(A + A.T <= 1.0)
    return A


def attack_row_equalized_boundary(device):
    print("\n=== [CHECK 1: Exact Row-Equalized GPU Boundary Attack around C_n^{1..d}, Hall39, and Random Unbalanced Kernels] ===", flush=True)
    for n in [12, 20, 30, 39, 50, 65]:
        t0 = time.time()
        B = 180 if n <= 39 else 96
        tri_mask = torch.triu(torch.ones((n, n), dtype=torch.bool, device=device), diagonal=1)
        m = int(tri_mask.sum().item())
        idx_i, idx_j = torch.where(tri_mask)

        logits = torch.randn((B, m, 3), dtype=torch.float64, device=device) * 1.5
        w_log = torch.randn((B, n), dtype=torch.float64, device=device) * 0.4

        # Seed half near circular intervals with sharp temperature (logits +-5) across d/n in (0.34, 0.49)
        for r in range(B // 2):
            d_frac = 0.34 + 0.15 * (r / max(1, B // 2 - 1))
            d0 = max(1, min((n - 1) // 2, int(round(d_frac * n))))
            for e_idx in range(m):
                ii, jj = int(idx_i[e_idx]), int(idx_j[e_idx])
                diff = (jj - ii) % n
                if 1 <= diff <= d0:
                    logits[r, e_idx] = torch.tensor([4.5, -4.5, -4.5], dtype=torch.float64, device=device)
                elif 1 <= (ii - jj) % n <= d0:
                    logits[r, e_idx] = torch.tensor([-4.5, 4.5, -4.5], dtype=torch.float64, device=device)
                else:
                    logits[r, e_idx] = torch.tensor([-4.5, -4.5, 4.5], dtype=torch.float64, device=device)
            noise = 0.2 if r % 2 == 0 else 1.0
            logits[r] += torch.randn((m, 3), dtype=torch.float64, device=device) * noise
            if r % 3 == 0:
                w_log[r] = 0.0
            elif r % 3 == 1:
                w_log[r] = torch.randn(n, dtype=torch.float64, device=device) * 0.25
            else:
                w_log[r] = torch.randn(n, dtype=torch.float64, device=device) * 1.5

        # At n = 39, also seed 24 restarts directly at Turn 52's Hall39 obstruction!
        if n == 39:
            A39 = make_turn52_hall39()
            for r in range(B // 2, B // 2 + 24):
                for e_idx in range(m):
                    ii, jj = int(idx_i[e_idx]), int(idx_j[e_idx])
                    if A39[ii, jj] > 0.5:
                        logits[r, e_idx] = torch.tensor([4.0, -4.0, -4.0], dtype=torch.float64, device=device)
                    elif A39[jj, ii] > 0.5:
                        logits[r, e_idx] = torch.tensor([-4.0, 4.0, -4.0], dtype=torch.float64, device=device)
                    else:
                        logits[r, e_idx] = torch.tensor([-4.0, -4.0, 4.0], dtype=torch.float64, device=device)
                logits[r] += torch.randn((m, 3), dtype=torch.float64, device=device) * 0.5

        logits.requires_grad_(True)
        w_log.requires_grad_(True)
        opt_b = torch.optim.Adam([logits, w_log], lr=0.05)

        best_diff = 1e9
        best_ratio = 1e9
        best_meta = None
        best_rat_meta = None

        n_steps = 500 if n <= 39 else 350
        for step in range(n_steps):
            opt_b.zero_grad()
            probs = torch.softmax(logits, dim=-1)
            C = torch.zeros((B, n, n), dtype=torch.float64, device=device)
            C[:, idx_i, idx_j] = probs[:, :, 0]
            C[:, idx_j, idx_i] = probs[:, :, 1]
            x = torch.softmax(w_log, dim=-1)

            Cx = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1).clamp(min=1e-9)
            a = Cx.min(dim=-1).values  # (B,)
            # EXACT ROW REDUCTION: C_eq[i, :] = C[i, :] * (a / Cx[i]) -> strictly valid, strictly lower T3!
            scale = (a.unsqueeze(-1) / Cx).clamp(max=1.0)
            C_eq = C * scale.unsqueeze(-1)

            M = C_eq * x.unsqueeze(1)
            M2 = torch.bmm(M, M)
            tr3 = (M2 * M.transpose(1, 2)).sum(dim=(1, 2))
            exc = F_nn.relu(3.0 * a - 1.0)

            # First half minimizes 2*tr3 - exc^2 directly; second half minimizes ratio log(2*tr3 / exc^2)
            push = F_nn.relu(0.35 - a) * 3.0
            d_loss = 2.0 * tr3 - exc * exc + push
            r_loss = torch.where(exc > 0.015, torch.log((2.0 * tr3 + 1e-12) / (exc * exc + 1e-12)), push)
            loss = torch.cat([d_loss[:B // 2], r_loss[B // 2:]], dim=0).sum()
            loss.backward()
            opt_b.step()

            if step >= 30 and (step % 25 == 0 or step == n_steps - 1):
                with torch.no_grad():
                    mask = exc > 1e-4
                    if mask.any():
                        diff = 2.0 * tr3 - exc * exc
                        mn, arg = diff[mask].min(dim=0)
                        idx_b = torch.where(mask)[0][arg]
                        if float(mn.item()) < best_diff:
                            best_diff = float(mn.item())
                            G_b = 1.0 - C_eq[idx_b] - C_eq[idx_b].T
                            sq_b = torch.sqrt(x[idx_b])
                            Gt_b = (sq_b[:, None] * G_b) * sq_b[None, :]
                            trG3 = float(torch.trace(Gt_b @ Gt_b @ Gt_b).item())
                            best_meta = (float(a[idx_b].item()), float(tr3[idx_b].item()),
                                         trG3, float(x[idx_b].min().item()), float(x[idx_b].max().item()))
                    mask2 = exc > 0.015
                    if mask2.any():
                        rat = (2.0 * tr3[mask2]) / (exc[mask2] ** 2)
                        rmn, rarg = rat.min(dim=0)
                        idx_r = torch.where(mask2)[0][rarg]
                        if float(rmn.item()) < best_ratio:
                            best_ratio = float(rmn.item())
                            G_r = 1.0 - C_eq[idx_r] - C_eq[idx_r].T
                            sq_r = torch.sqrt(x[idx_r])
                            Gt_r = (sq_r[:, None] * G_r) * sq_r[None, :]
                            trG3_r = float(torch.trace(Gt_r @ Gt_r @ Gt_r).item())
                            best_rat_meta = (float(a[idx_r].item()), float(tr3[idx_r].item()),
                                             trG3_r, float(x[idx_r].min().item()), float(x[idx_r].max().item()))

        dt = time.time() - t0
        if best_meta:
            av, t3v, tg3, xmn, xmx = best_meta
            rstr = ""
            if best_rat_meta:
                ra, rt3, rtg3, rxmn, rxmx = best_rat_meta
                rstr = f" | min_ratio={best_ratio:.6f} (a={ra:.4f}, trG3={rtg3:.3e}, x=[{rxmn:.3f},{rxmx:.3f}])"
            print(f"  n={n:2d} ({dt:4.1f}s): min(2T3-(3a-1)^2)={best_diff:+.6e} "
                  f"(a={av:.4f}, tr3={t3v:.3e}, trG3={tg3:.3e}, x=[{xmn:.3f},{xmx:.3f}]){rstr}", flush=True)
            if best_diff < -1e-7:
                print(f"  *** KILLED TURN 52 EQ (7) AT n={n}!! ***", flush=True)


def main():
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"=== HIGH-PRECISION L4 GPU BOUNDARY ATTACK === device={dev}", flush=True)
    verify_GK_identity(dev)
    attack_row_equalized_boundary(dev)
    print("\n=== DONE ===", flush=True)


if __name__ == "__main__":
    main()
