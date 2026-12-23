#!/usr/bin/env python3
import json, sys, numpy as np
sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/strategy_review_s57")
import triage_pass1 as tp

d = json.load(open("/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/gpu_attack2_sat_rigidity/attack2_p2_checkpoint.json"))
for idx, r in enumerate(d["top_sat_prime"]):
    A = np.array(r["A"], dtype=int)
    n = len(A)
    G = 1 - np.eye(n, dtype=int) - A - A.T
    x = np.array(r["x"], dtype=float)
    p = np.array(r["p"], dtype=float)
    # Check C_t rising across t in [0.05..1.0]
    rising = []
    for t in [0.05, 0.25, 0.50, 0.75, 1.0]:
        v, xt, pt = tp.ct_game_value(A, t)
        if np.min(xt) > 1e-6 and np.min(pt) > 1e-6:
            sl = float(pt @ (A - A.T) @ xt)
            if sl > 1e-7:
                RA = tp.solve_RA_poly(A, xt, pt, pt)
                RAT = tp.solve_RA_poly(A.T, pt, xt, xt)
                R = 0.5 * (RA + RAT)
                B = (1.0 - t) * sl / 3.0 + float(np.sum((pt - xt) ** 2)) / 6.0
                rising.append((t, round(v, 5), round(sl, 5), round(R - B, 6)))
    dx = A @ x; lx = A.T @ x; gx = G @ x
    gp_x = float(np.max((lx * gx - dx * dx) / (dx * dx)))
    dp = A.T @ p; lp = A @ p; gp = G @ p
    gp_p = float(np.max((lp * gp - dp * dp) / (dp * dp)))
    # Also check how close to balanced each row is (max_i |l_i - d_i| / d_i) and min_i (K_i)
    lam_val = r["lam"]; imb = r["imbal_L1"]; irr = r["irreg_L1"]; tt = r["tt"]
    print(f"#{idx} n={n:2d} lam={lam_val:.6f} imb={imb:.4f} irr={irr:.4f} TT={tt:2d} | gp(x)={gp_x:+.5f} gp(p)={gp_p:+.5f} | rising={rising}")
