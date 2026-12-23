#!/usr/bin/env python3
import json
import sys
import numpy as np

sys.path.insert(0, "research/dag_ch/astra_directed_coffee_drop")
sys.path.insert(0, "research/dag_ch/strategy_review_s57")
import triage_pass1 as tp

d = json.load(open("research/dag_ch/gpu_attack2_sat_rigidity/attack2_p4_checkpoint.json"))
print("=== PHASE 4 BEST GAP-PRODUCT HITS (EXACT FLOAT64 AUDIT) ===")
for k in ["best_unweighted_gp", "best_fs_gp", "best_raw_gp"]:
    item = d[k]
    A = np.array(item["A"], dtype=int)
    n = len(A)
    tf = int(((A @ A) * A.T).sum()) == 0
    G = 1 - np.eye(n, dtype=int) - A - A.T
    sat = bool(np.all((A @ A > 0)[G == 1]))
    x = np.ones(n) / n if k == "best_unweighted_gp" else np.array(item["x"], dtype=float)
    x = np.maximum(x, 0.0); x /= x.sum()
    dx = A @ x; lx = A.T @ x; gx = G @ x
    rel = (lx * gx - dx * dx) / (dx * dx)
    imbal_w = float(np.sum(x * np.abs(dx - lx)))
    print(f"  {k}: n={n} tf={tf} sat={sat} max_rel={rel.max():+.6f} imbal_w={imbal_w:.5f} min_x={x.min():.5f} src={item['source']}")

print("\n=== PHASE 4 TOP PRIME SATURATED EXTREMIZERS — EXACT ASTRA #3 COFFEE DROP AUDIT ===")
worst_rmb = None
n_rising = 0
for idx, r in enumerate(d["top_sat_prime"][:20]):
    A = np.array(r["A"], dtype=int)
    n = len(A)
    G = 1 - np.eye(n, dtype=int) - A - A.T
    x = np.array(r["x"], dtype=float)
    dx = A @ x; lx = A.T @ x; gx = G @ x
    gp_x = float(np.max((lx * gx - dx * dx) / (dx * dx)))
    rising = []
    if n <= 18:
        for t in [0.05, 0.25, 0.50, 0.75, 1.0]:
            v, xt, pt = tp.ct_game_value(A, t)
            if np.min(xt) > 1e-6 and np.min(pt) > 1e-6:
                sl = float(pt @ (A - A.T) @ xt)
                if sl > 1e-7:
                    RA = tp.solve_RA_poly(A, xt, pt, pt)
                    RAT = tp.solve_RA_poly(A.T, pt, xt, xt)
                    R = 0.5 * (RA + RAT)
                    B = (1.0 - t) * sl / 3.0 + float(np.sum((pt - xt) ** 2)) / 6.0
                    rmb = R - B
                    rising.append((t, round(v, 5), round(sl, 5), round(rmb, 6)))
                    n_rising += 1
                    if worst_rmb is None or rmb > worst_rmb:
                        worst_rmb = rmb
    print(f"  #{idx+1:2d} n={n:2d} lam={r['lam']:.6f} imbal_w={r['imbal_w']:.5f} TT={r['tt']:3d} Var(l)={r['var_din_x']:.5f} | gp(x)={gp_x:+.5f} | rising={rising}")

print(f"\nSUMMARY: audited {min(20, len(d['top_sat_prime']))} prime saturated extremizers, rising points={n_rising}, EXACT worst (R - B)={worst_rmb}")
