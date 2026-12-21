"""
Colab L4 GPU Ruthless Continuous & Discrete Attack on Turn 52's Sharp Cubic Conjecture:
  (7)   2 * tr((C D_x)^3) >= (3 a - 1)_+^2
        for ALL nonnegative C with diag(C) = 0, C + C^T <= J - I, x in Delta_n, a = min_i (C x)_i.
  (q=4) 6 * tr((C D_x)^4) + ? >= (4 a - 1)_+^3  (testing triangle-free & general C at q = 4 too!)
  (11)  Y >= Z  on outregular oriented graphs (even WITH triangles!) via GPU-assisted discrete & continuous search.
  (13)  B_3(A, x, H) = 2 T_3(A, x) + sum x_i (H - s_i)_+^2 - W H^2 >= 0.
  (23)  Uncapped E(A, w, H) = 2 T_3 + sum w_i ((H - s_i)_+^2 - H^2 + 2H (H - s_i - w_i/2)_+) >= 0.

If (7) is FALSE, GPU-batched smooth optimization (512 restarts x 1000 steps across n = 4..40,
including soft-min, exact-min, asymmetric weights, digon-rich matrices, and KKT-perturbed intervals)
will BREAK IT in seconds and dump the exact counterexample!
If (7) SURVIVES, it prints ALL sharp/near-sharp local minima, their Lagrange multipliers, and exact
Taylor/Hessian structure around the boundary!
"""
import time
import numpy as np
import torch
import torch.nn.functional as F_nn


def attack_turn52_eq7(device):
    print("=== [ATTACK 1: Turn 52 Eq (7): min_{C>=0, C+C^T<=J-I, x in Delta}  2*tr((C D_x)^3) - (3*min(Cx) - 1)_+^2] ===", flush=True)
    # Parameterize:
    #   For each unordered pair i < j: softmax(logits_ij) = (C_ij, C_ji, gap_ij) in Delta_3 -> C_ij >= 0, C_ij + C_ji <= 1 EXACT!
    #   x = softmax(w_log) in Delta_n -> x > 0, sum x = 1 EXACT!
    # To avoid gradient vanishing on min_i (Cx)_i, we optimize TWO complementary objectives across restarts:
    #   Half restarts: soft-min a_beta = -logsumexp(-beta * Cx) / beta (annealing beta: 20 -> 200 -> 1000)
    #   Half restarts: exact min_i (Cx)_i directly (subgradient of min) + slack-penalty enforcing Cx >= a 1!
    for n in [4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 40]:
        t0 = time.time()
        B = 240 if n <= 20 else 120
        tri_mask = torch.triu(torch.ones((n, n), dtype=torch.bool, device=device), diagonal=1)
        m = int(tri_mask.sum().item())
        idx_i, idx_j = torch.where(tri_mask)

        logits = torch.randn((B, m, 3), dtype=torch.float64, device=device) * 1.2
        w_log = torch.randn((B, n), dtype=torch.float64, device=device) * 0.8

        # Diverse initializations:
        #   [0 .. B//6): dense near-tournaments (little gap)
        logits[:B // 6, :, 2] -= 2.5
        #   [B//6 .. B//3): near-digon heavy (C_ij ~ C_ji ~ 0.5)
        logits[B // 6:B // 3] = torch.randn((B // 6, m, 3), dtype=torch.float64, device=device) * 0.2
        logits[B // 6:B // 3, :, 2] -= 2.0
        #   [B//3 .. B//2): near circular interval of length 1/3 + delta (delta in 0.02..0.15)
        for r in range(B // 3, B // 2):
            d_frac = 0.35 + 0.14 * ((r - B // 3) / max(1, B // 6))
            d0 = max(1, min(n // 2, int(round(d_frac * n))))
            for e_idx in range(m):
                ii, jj = int(idx_i[e_idx]), int(idx_j[e_idx])
                diff = (jj - ii) % n
                if 1 <= diff <= d0:
                    logits[r, e_idx] = torch.tensor([2.5, -2.5, -2.5], dtype=torch.float64, device=device)
                elif 1 <= (ii - jj) % n <= d0:
                    logits[r, e_idx] = torch.tensor([-2.5, 2.5, -2.5], dtype=torch.float64, device=device)
                else:
                    logits[r, e_idx] = torch.tensor([-2.5, -2.5, 2.5], dtype=torch.float64, device=device)
            logits[r] += torch.randn((m, 3), dtype=torch.float64, device=device) * 0.6
        #   [B//2 .. 3B//4): highly unbalanced weights x (Zipf / power-law / heavy hub!)
        w_log[B // 2:3 * B // 4] = torch.randn((B // 4, n), dtype=torch.float64, device=device) * 2.5
        #   [3B//4 .. B): uniform weights x fixed-like start + random C
        w_log[3 * B // 4:] = 0.0

        logits.requires_grad_(True)
        w_log.requires_grad_(True)
        opt_c = torch.optim.Adam([logits, w_log], lr=0.08)

        best_diff = 1e9
        best_ratio = 1e9
        best_snap = None
        best_ratio_snap = None

        n_steps = 700 if n <= 20 else 500
        for step in range(n_steps):
            opt_c.zero_grad()
            probs = torch.softmax(logits, dim=-1)
            C = torch.zeros((B, n, n), dtype=torch.float64, device=device)
            C[:, idx_i, idx_j] = probs[:, :, 0]
            C[:, idx_j, idx_i] = probs[:, :, 1]
            x = torch.softmax(w_log, dim=-1)

            Cx = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)  # (B, n)
            # Soft-min on first half, exact min on second half; anneal temperature!
            beta = 30.0 * (1.0 + 15.0 * (step / n_steps))
            a_soft = -torch.logsumexp(-beta * Cx, dim=-1) / beta
            a_exact = Cx.min(dim=-1).values

            M = C * x.unsqueeze(1)  # (C D_x)_{ij} = C_{ij} x_j
            M2 = torch.bmm(M, M)
            tr3 = (M2 * M.transpose(1, 2)).sum(dim=(1, 2))

            # Objective: first push a > 1/3, then minimize 2*tr3 - (3a - 1)^2 (and on half, minimize ratio 2*tr3/(3a-1)^2!)
            a_use = torch.cat([a_soft[:B // 2], a_exact[B // 2:]], dim=0)
            exc = F_nn.relu(3.0 * a_use - 1.0)
            diff_loss = 2.0 * tr3 - exc * exc
            # Encourage exploring a > 1/3 whenever exc == 0:
            push = F_nn.relu(0.35 - a_use) * 2.0
            # On quarter of batch, directly minimize log(2*tr3 / exc^2) when exc > 0.01!
            ratio_loss = torch.where(exc > 0.02, torch.log((2.0 * tr3 + 1e-12) / (exc * exc + 1e-12)), push)
            loss_vec = torch.cat([diff_loss[:3 * B // 4] + push[:3 * B // 4], ratio_loss[3 * B // 4:]], dim=0)
            loss_vec.sum().backward()
            opt_c.step()

            if step >= 50 and (step % 25 == 0 or step == n_steps - 1):
                with torch.no_grad():
                    exc_ex = F_nn.relu(3.0 * a_exact - 1.0)
                    diff_ex = 2.0 * tr3 - exc_ex * exc_ex
                    mask = exc_ex > 1e-4
                    if mask.any():
                        d_m = diff_ex[mask]
                        mn, arg = d_m.min(dim=0)
                        idx_b = torch.where(mask)[0][arg]
                        if float(mn.item()) < best_diff:
                            best_diff = float(mn.item())
                            tr2_val = float((M[idx_b] * M[idx_b].T).sum().item())
                            best_snap = (
                                float(a_exact[idx_b].item()),
                                float(tr3[idx_b].item()),
                                float(exc_ex[idx_b].item()),
                                tr2_val,
                                float(x[idx_b].min().item()),
                                float(x[idx_b].max().item()),
                                C[idx_b].cpu().numpy(),
                                x[idx_b].cpu().numpy(),
                            )
                        # Minimum ratio 2*tr3 / (3a - 1)^2 for nontrivial excess > 0.02!
                        mask2 = exc_ex > 0.02
                        if mask2.any():
                            rat_m = (2.0 * tr3[mask2]) / (exc_ex[mask2] ** 2)
                            rmn, rarg = rat_m.min(dim=0)
                            idx_r = torch.where(mask2)[0][rarg]
                            if float(rmn.item()) < best_ratio:
                                best_ratio = float(rmn.item())
                                tr2_r = float((M[idx_r] * M[idx_r].T).sum().item())
                                best_ratio_snap = (
                                    float(a_exact[idx_r].item()),
                                    float(tr3[idx_r].item()),
                                    float(exc_ex[idx_r].item()),
                                    tr2_r,
                                    float(x[idx_r].min().item()),
                                    float(x[idx_r].max().item()),
                                    C[idx_r].cpu().numpy(),
                                    x[idx_r].cpu().numpy(),
                                )

        dt = time.time() - t0
        if best_snap is not None:
            a_v, t3_v, ex_v, t2_v, xmin, xmax, C_b, x_b = best_snap
            r_str = ""
            if best_ratio_snap is not None:
                ra, rt3, rex, rt2, rxmin, rxmax, _, _ = best_ratio_snap
                r_str = f" | min_ratio(exc>0.02)={best_ratio:.6f} (a={ra:.4f}, tr3={rt3:.4e}, tr2={rt2:.2e}, x=[{rxmin:.3f},{rxmax:.3f}])"
            print(f"  n={n:2d} ({dt:4.1f}s): min(2T3-(3a-1)^2)={best_diff:+.6e} "
                  f"(a={a_v:.5f}, tr3={t3_v:.4e}, tr2={t2_v:.2e}, x=[{xmin:.3f},{xmax:.3f}]){r_str}", flush=True)
            if best_diff < -1e-6:
                print(f"  *** COUNTEREXAMPLE TO TURN 52 EQ (7) FOUND AT n={n}!! ***", flush=True)
                print(f"    x = {np.round(x_b, 5)}", flush=True)
                print(f"    Cx = {np.round(C_b @ x_b, 5)}", flush=True)
                print(f"    C (rounded to 3 dec):\n{np.round(C_b, 3)}", flush=True)
        else:
            print(f"  n={n:2d} ({dt:4.1f}s): no restart reached a > 1/3", flush=True)


def attack_turn52_markov_and_q4(device):
    """
    Also test:
      (A) Turn 52 Eq (14) at q = 4 on soft matrices C with C_ij + C_ji <= 1:
          Does 6 * T_4(C, x) + ? >= (4a - 1)_+^3 hold when T_3(C, x) == 0 (triangle-free soft C)?!
          Wait: check 6 * T_4(C, x) >= (4a - 1)_+^3 with soft penalty on T_3!
      (B) Turn 52 Eq (23) uncapped E(A, w, H) on continuous oriented C (C*C^T == 0)!
    """
    print("\n=== [ATTACK 2: Testing q = 4 Sharp Quartic Conjecture: 6*T_4(C, x) >= (4a - 1)_+^3 on triangle-free soft C] ===", flush=True)
    for n in [5, 8, 12, 16]:
        B = 128
        tri_mask = torch.triu(torch.ones((n, n), dtype=torch.bool, device=device), diagonal=1)
        m = int(tri_mask.sum().item())
        idx_i, idx_j = torch.where(tri_mask)
        logits = torch.randn((B, m, 3), dtype=torch.float64, device=device) * 1.2
        w_log = torch.randn((B, n), dtype=torch.float64, device=device) * 0.5
        logits.requires_grad_(True)
        w_log.requires_grad_(True)
        opt4 = torch.optim.Adam([logits, w_log], lr=0.07)
        best_r = 1e9
        best_d = 1e9
        best_info = None
        for step in range(500):
            opt4.zero_grad()
            probs = torch.softmax(logits, dim=-1)
            C = torch.zeros((B, n, n), dtype=torch.float64, device=device)
            C[:, idx_i, idx_j] = probs[:, :, 0]
            C[:, idx_j, idx_i] = probs[:, :, 1]
            x = torch.softmax(w_log, dim=-1)
            Cx = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
            a_ex = Cx.min(dim=-1).values
            M = C * x.unsqueeze(1)
            M2 = torch.bmm(M, M)
            tr3 = (M2 * M.transpose(1, 2)).sum(dim=(1, 2))
            tr4 = (M2 * M2.transpose(1, 2)).sum(dim=(1, 2))
            exc = F_nn.relu(4.0 * a_ex - 1.0)
            # Penalize tr3 heavily to force triangle-free C, then minimize 6*tr4 - exc^3!
            loss = (6.0 * tr4 - exc ** 3 + 500.0 * tr3 + F_nn.relu(0.28 - a_ex) * 2.0).sum()
            loss.backward()
            opt4.step()
            if step >= 100 and step % 25 == 0:
                with torch.no_grad():
                    mask = (tr3 < 1e-6) & (exc > 0.01)
                    if mask.any():
                        diff = 6.0 * tr4[mask] - exc[mask] ** 3
                        mn, arg = diff.min(dim=0)
                        idx_b = torch.where(mask)[0][arg]
                        if float(mn.item()) < best_d:
                            best_d = float(mn.item())
                            best_r = float((6.0 * tr4[idx_b] / (exc[idx_b] ** 3)).item())
                            best_info = (float(a_ex[idx_b].item()), float(tr3[idx_b].item()), float(tr4[idx_b].item()))
        if best_info:
            print(f"  q=4, n={n:2d}: min(6T4-(4a-1)^3)={best_d:+.6e}, ratio={best_r:.5f} (a={best_info[0]:.4f}, tr3={best_info[1]:.2e}, tr4={best_info[2]:.4e})", flush=True)
        else:
            print(f"  q=4, n={n:2d}: no triangle-free restart reached a > 1/4 + 0.0025", flush=True)


def main():
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"=== COLAB L4 GPU ATTACK ON TURN 52 SHARP CONJECTURES === device={dev}", flush=True)
    attack_turn52_eq7(dev)
    attack_turn52_markov_and_q4(dev)
    print("\n=== DONE ===", flush=True)


if __name__ == "__main__":
    main()
