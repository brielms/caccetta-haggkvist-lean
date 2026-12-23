import json
import numpy as np

d = json.load(open("research/dag_ch/gpu_attack2_sat_rigidity/attack2_p3_checkpoint.json"))
for idx in range(min(5, len(d["top_sat_prime"]))):
    r = d["top_sat_prime"][idx]
    A = np.array(r["A"], dtype=np.int64)
    x = np.array(r["x"], dtype=np.float64)
    n = len(A)
    G = 1 - np.eye(n, dtype=np.int64) - A - A.T
    dx = A @ x
    lx = A.T @ x
    gx = G @ x
    gp = lx * gx - dx * dx
    K = 3 * dx + x - 1
    u = np.ones(n) / n
    du = A @ u
    lu = A.T @ u
    gu = G @ u
    gpu = lu * gu - du * du
    # Exact blowup/homomorphism densities weighted by x:
    c_edge = float(x @ dx)
    E_d2 = float(x @ (dx * dx))
    E_l2 = float(x @ (lx * lx))
    Var_d = E_d2 - c_edge ** 2
    Var_l = E_l2 - c_edge ** 2
    # Weighted ordered TT density: sum_{i,j,k} x_i x_j x_k A_ij A_jk A_ik
    X = np.diag(x)
    p_tt = float(np.sum((X @ A @ X @ A @ X) * A))
    # Weighted directed 4-cycle density: tr((XA)^4)
    XA = X @ A
    p_c4 = float(np.trace(XA @ XA @ XA @ XA))
    p_c5 = float(np.trace(XA @ XA @ XA @ XA @ XA))
    print(f"=== #{idx+1} n={n} lam={r['lam']:.6f} (imbal_w={float(np.sum(x*np.abs(dx-lx))):.5f}) ===")
    print(f"  c_edge={c_edge:.6f} | TT={p_tt:.6f} | C4={p_c4:.6f} | C5={p_c5:.6f} | Var(d)={Var_d:.6f} | Var(l)={Var_l:.6f}")
    print(f"  E[lg-d^2](x)={float(x @ gp):+.6f} | min/max gp(x)={float(gp.min()):+.5f} / {float(gp.max()):+.5f} (>=0: {int((gp>=0).sum())}/{n})")
    print(f"  min/max gp(u)={float(gpu.min()):+.5f} / {float(gpu.max()):+.5f} (>=0: {int((gpu>=0).sum())}/{n})")
    print(f"  dx={np.round(dx, 4).tolist()}")
    print(f"  lx={np.round(lx, 4).tolist()}")
    # Spectral window check: |lx - (1-dx)/2| vs sqrt((1-3*dx)*(1+dx))/2
    win_half = np.sqrt(np.maximum(0.0, (1.0 - 3.0 * dx - x) * (1.0 + dx - x))) * 0.5
    dist_mid = np.abs(lx - 0.5 * (1.0 - x - dx))
    print(f"  min(dist_mid - win_half)={float((dist_mid - win_half).min()):+.5f} (<=0 means vertex inside safe window!)")
