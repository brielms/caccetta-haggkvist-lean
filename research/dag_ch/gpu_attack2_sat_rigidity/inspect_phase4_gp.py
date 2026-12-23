import json
import numpy as np

d = json.load(open("research/dag_ch/gpu_attack2_sat_rigidity/attack2_p4_checkpoint.json"))
for k in ["best_unweighted_gp", "best_fs_gp", "best_raw_gp"]:
    item = d[k]
    A = np.array(item["A"], dtype=np.int64)
    n = len(A)
    G = 1 - np.eye(n, dtype=np.int64) - A - A.T
    x = np.ones(n) / n if k == "best_unweighted_gp" else np.array(item["x"], dtype=np.float64)
    x = np.maximum(x, 0.0); x /= x.sum()
    dx = A @ x; lx = A.T @ x; gx = G @ x
    rel = (lx * gx - dx * dx) / (dx * dx)
    K = 3 * dx + x - 1
    win_half = np.sqrt(np.maximum(0.0, (1.0 - 3.0 * dx - x) * (1.0 + dx - x))) * 0.5
    dist_mid = np.abs(lx - 0.5 * (1.0 - x - dx))
    i_star = int(np.argmax(rel))
    print(f"=== {k} (n={n}, src={item['source']}) ===")
    print(f"  max_rel={rel.max():+.6f} at v={i_star}: d={dx[i_star]:.4f}, l={lx[i_star]:.4f}, g={gx[i_star]:.4f}, K={K[i_star]:+.4f}")
    print(f"  count(rel >= 0) = {int((rel >= 0).sum())}/{n} | min_rel={rel.min():+.5f} | median_rel={float(np.median(rel)):+.5f}")
    print(f"  d range=[{dx.min():.4f}, {dx.max():.4f}], l range=[{lx.min():.4f}, {lx.max():.4f}], g range=[{gx.min():.4f}, {gx.max():.4f}]")
    print(f"  max_i(3*d_i + x_i) = {(3*dx+x).max():.5f}, min_i(3*d_i + x_i) = {(3*dx+x).min():.5f}")
    print(f"  spectral gap min(dist_mid - win_half) = {(dist_mid - win_half).min():+.5f}")
