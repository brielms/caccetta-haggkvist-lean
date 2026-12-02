"""
Test the Bounded-Weight LP Relaxation of §2 / VGL:
  Primal: min sum_{x in H} w(x)
          s.t. 0 <= w(x) <= 1,
               sum_{y in outN_H(x)} w(y) >= p(x)  for all x with p(x) > m.
  Note: if inN(v) = empty, LP sets w(v) = 0, so compare LP_opt against
        sum_{k = m + 1}^rho k  (i.e. bound - 1)!

Test on:
1. Extremal strongly connected cores K from kn_probe_sc.py (here H = {v} U K, so LP_opt(K) vs sum_{i < T} (rho - i)_+).
2. Tight Case 2 graphs (C_{q+1}+A, TT, qq1).
3. Random sparse q-free digraphs and ALL dip-ladder / clump-wave controls!
"""
import numpy as np
from scipy.optimize import linprog
import checkpoints.kernel_20261201.kn_probe_sc as sc


def solve_bounded_lp(adj, p, m_thr=0):
    """
    adj: n x n 0/1 matrix.
    p: length-n list of ints.
    min sum w_x s.t. 0 <= w_x <= 1, and for all x with p[x] > m_thr: sum_{y: adj[x][y]=1} w_y >= p[x].
    """
    n = len(adj)
    c = np.ones(n)
    A_ub = []
    b_ub = []
    for x in range(n):
        if p[x] > m_thr:
            row = [-float(adj[x][y]) for y in range(n)]
            A_ub.append(row)
            b_ub.append(-float(p[x]))
    bounds = [(0.0, 1.0)] * n
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    return res.fun, res.x, -res.ineqlin.marginals if res.ineqlin is not None else None


def check_scc_cores():
    print("=== 1. Bounded LP on extremal SCC cores H = {v} U K ===")
    cases = [
        (3, 3, 2, 6),
        (4, 3, 3, 7),
        (4, 4, 3, 10),
        (5, 3, 4, 8),
        (5, 4, 4, 11),
        (5, 4, 4, 12),
        (5, 5, 4, 15),
    ]
    for q, rho, T, nK in cases:
        st, dt, adjK = sc.solve_sc_core(q, rho, T, nK, time_limit=15.0)
        if adjK is None:
            continue
        # Build H = {v=0} U K (shifted by +1), v -> {1..rho}
        n = nK + 1
        adj = [[0] * n for _ in range(n)]
        for u in range(rho):
            adj[0][u + 1] = 1
        for u in range(nK):
            for v in range(nK):
                adj[u + 1][v + 1] = adjK[u][v]
        # BFS dist from v=0
        dist = [999] * n
        dist[0] = 0
        qb = [0]
        while qb:
            u = qb.pop(0)
            for v in range(n):
                if adj[u][v] and dist[v] == 999:
                    dist[v] = dist[u] + 1
                    qb.append(v)
        m_thr = max(0, rho - T)
        p = [max(m_thr, rho - dist[u]) for u in range(n)]
        # Target for H \ {v} (since w(v)=0 in LP): sum_{i < T} (rho - i)_+
        target = sum(max(0, rho - i) for i in range(T))
        opt, w, alpha = solve_bounded_lp(adj, p, m_thr=m_thr)
        flag = "OK" if opt >= target - 1e-6 else "VIOLATION!!!"
        print(f"  (q={q}, rho={rho}, T={T}, nK={nK}): LP_opt={opt:.4f}, target={target}, nK={nK} -> {flag}")
        if opt < target - 1e-6:
            print(f"    w = {[round(float(x), 3) for x in w]}")


def check_c_plus_a():
    print("\n=== 2. Bounded LP on C_{q+1} + A ===")
    for q in range(3, 9):
        # Build C_{q+1} + A: v=0, C={1..q+1}, A_1 (q-2), A_2 (q-2), A_3 (q-3), ..., A_{q-2} (2)
        layers = [[0], list(range(1, q + 2))]
        cur = q + 2
        if q >= 3:
            sizes = [q - 2] + [q - j for j in range(2, q - 1)]
            # Wait: for T=q-1, layers are 0(1), 1(q+1), 2(q-2), 3(q-2), 4(q-3), ..., q-1(2)
            sizes = [q - 2] + [q - 2 - k for k in range(q - 3)] if q >= 4 else [1]
            # Wait: let's check q=3: [1, 4, 1], sum=6. q=4: [1, 5, 2, 2], sum=10. q=5: [1, 6, 3, 3, 2], sum=15.
            if q == 3:
                sizes = [1]
            else:
                sizes = [q - 2, q - 2] + list(range(q - 3, 1, -1))
            for sz in sizes:
                layers.append(list(range(cur, cur + sz)))
                cur += sz
        n = cur
        adj = [[0] * n for _ in range(n)]
        for c in layers[1]:
            adj[0][c] = 1
        C = layers[1]
        for idx, c in enumerate(C):
            adj[c][C[(idx + 1) % len(C)]] = 1
            for a in layers[2]:
                adj[c][a] = 1
        for li in range(2, len(layers) - 1):
            for u in layers[li]:
                for v in layers[li + 1]:
                    adj[u][v] = 1
        rho = q
        T = q - 1
        m_thr = 1
        p = [0] * n
        for li, vs in enumerate(layers):
            for u in vs:
                p[u] = max(m_thr, rho - li)
        target = sum(max(0, rho - i) for i in range(T))
        opt, w, _ = solve_bounded_lp(adj, p, m_thr=m_thr)
        flag = "OK" if opt >= target - 1e-6 else "VIOLATION!!!"
        print(f"  C_{q+1}+A (n={n}, target={target}): LP_opt={opt:.4f} -> {flag}")


def check_blowup_circulant():
    print("\n=== 3. Bounded LP on circulants C_{qd+1}(1..d) with VGL_0 (p=d) ===")
    for q in [3, 4, 5, 6]:
        for d in range(2, q + 1):
            n = q * d + 1
            adj = [[0] * n for _ in range(n)]
            for u in range(n):
                for s in range(1, d + 1):
                    adj[u][(u + s) % n] = 1
            p = [d] * n
            target = d * (d + 1) // 2
            opt, _, _ = solve_bounded_lp(adj, p, m_thr=0)
            # In regular d-out circulant, every w = 1 gives outdeg = d, wait: w_x = 1 is unique feasible!
            print(f"  C_{n}(1..{d}) (q={q}, d={d}): LP_opt={opt:.2f}, target={target}")


if __name__ == "__main__":
    check_scc_cores()
    check_c_plus_a()
    check_blowup_circulant()
