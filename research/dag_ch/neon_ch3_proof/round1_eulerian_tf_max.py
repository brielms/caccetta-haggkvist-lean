#!/usr/bin/env python3
"""
Exact check: Can a weighted-Eulerian (Ax = A^T x) triangle-free oriented graph have
x^T A x > 1/3 (or unweighted Eulerian |A| > n(n-1)/3)?
Wait: If YES, then Eulerian Mean SNC (and large-t Skew-OAI) is FALSE!
If NO (max = 1/3), that would be an EXTRAORDINARY structural theorem!

Also test the exact block construction:
  O_v = T_k, I_v = T_k, G_v = independent/circulant, plus optimal Eulerian subgraph of
  C_4[T_k, T_k, T_k, T_k] and C_7^{1,2}[T_k, ...], AND direct MILP/LP-relaxation!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round1_eulerian_tf_max.py
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261231)


def max_eulerian_subgraph_density(H):
    """
    Given a TF oriented graph H (possibly dense, like C_4[T_k,...] or C_7^{1,2}[T_k,...]),
    find the MAXIMUM weight of a fractional Eulerian subgraph f in [0, H] (so f_{ij} <= H_{ij},
    sum_j f_{ij} = sum_j f_{ji} for all i)!
    Wait: that's an EXACT LP! And since the circulation polytope is TOTALLY UNIMODULAR,
    the LP optimum IS ATTAINED BY A BINARY (0/1) EULERIAN SUBGRAPH OF H!!
    """
    n = H.shape[0]
    eu, ev = np.where(H == 1)
    m = len(eu)
    c = -np.ones(m)  # maximize sum f_e
    A_eq = np.zeros((n, m))
    for idx in range(m):
        A_eq[eu[idx], idx] = 1.0
        A_eq[ev[idx], idx] = -1.0
    b_eq = np.zeros(n)
    res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    assert res.success
    f = res.x
    # Verify binary (or nearly binary)
    A = np.zeros((n, n), dtype=int)
    for idx in range(m):
        if f[idx] > 0.5:
            A[eu[idx], ev[idx]] = 1
    assert np.all(A.sum(axis=1) == A.sum(axis=0))
    return int(A.sum()), float(A.sum()) / (n * n), float(A.sum()) / (n * (n - 1)), A


def blowup_Tk(base, k):
    nb = base.shape[0]
    n = nb * k
    H = np.zeros((n, n), dtype=int)
    Tk = np.triu(np.ones((k, k), dtype=int), 1)
    for u in range(nb):
        for v in range(nb):
            if u == v:
                H[u*k:(u+1)*k, u*k:(u+1)*k] = Tk
            elif base[u, v] == 1:
                H[u*k:(u+1)*k, v*k:(v+1)*k] = 1
    assert np.trace(H @ H @ H) == 0
    return H


def circ(n, steps):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in steps: A[i, (i + s) % n] = 1
    return A


def run():
    print("=" * 92)
    print("EXACT MAXIMUM EULERIAN SUBGRAPH OF DENSE TRIANGLE-FREE DIGRAPHS (TU CIRCULATION LP!)")
    print("=" * 92)
    for name, base, k in [
        ("C4[T_8]", circ(4, [1]), 8),
        ("C4[T_16]", circ(4, [1]), 16),
        ("C7^{1,2}[T_6]", circ(7, [1, 2]), 6),
        ("C7^{1,2}[T_10]", circ(7, [1, 2]), 10),
        ("C10^{1,2,3}[T_5]", circ(10, [1, 2, 3]), 5),
        ("C13^{1,2,3,4}[T_4]", circ(13, [1, 2, 3, 4]), 4),
    ]:
        H = blowup_Tk(base, k)
        n = H.shape[0]
        m_eul, d_n2, d_nn1, A = max_eulerian_subgraph_density(H)
        N2 = ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)
        snc_diff = int(A.sum() - N2.sum())
        print(f"  {name:<18} n={n:3d} | H dens={H.sum()/(n*n):.5f} | max Eul |A|={m_eul:4d} "
              f"| |A|/n^2={d_n2:.5f} | |A|/(n(n-1))={d_nn1:.5f} | sum(d+ - d++)={snc_diff:+d}")

    # Also try greedy maximal TF graphs on n = 10..20 and take their max Eulerian subgraph!
    best_d = 0.0
    best_info = None
    for trial in range(100):
        n = int(rng.integers(10, 22))
        # Build a dense TF graph: start with C_4[T_a, T_b, T_c, T_d] or random maximal TF!
        H = np.zeros((n, n), dtype=int)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < 0.5:
                H[i, j] = 1
                if np.trace(H @ H @ H) > 0:
                    H[i, j] = 0
                    H[j, i] = 1
                    if np.trace(H @ H @ H) > 0:
                        H[j, i] = 0
            else:
                H[j, i] = 1
                if np.trace(H @ H @ H) > 0:
                    H[j, i] = 0
                    H[i, j] = 1
                    if np.trace(H @ H @ H) > 0:
                        H[i, j] = 0
        m_eul, d_n2, d_nn1, A = max_eulerian_subgraph_density(H)
        if d_nn1 > best_d:
            best_d = d_nn1
            best_info = (n, m_eul, d_n2, d_nn1, A.copy())
    n, m_eul, d_n2, d_nn1, A = best_info
    print(f"  100 random maximal TF graphs: best Eul |A|/(n(n-1)) = {d_nn1:.5f} (|A|/n^2={d_n2:.5f}, n={n})")

    # ALSO TEST: C_4[T_a, T_b, T_c, T_d] with UNEQUAL block sizes (e.g. a=10, b=10, c=2, d=2)!
    print("\n--- Testing unequal block sizes C_4[T_a, T_b, T_c, T_d] & 3-block (I_v, O_v, G_v) ---")
    for sizes in [(10, 10, 4, 4), (12, 12, 6, 2), (10, 2, 10, 2), (12, 8, 4, 8), (15, 15, 10, 1)]:
        n = sum(sizes)
        H = np.zeros((n, n), dtype=int)
        offs = [0]
        for s in sizes: offs.append(offs[-1] + s)
        for b in range(4):
            s0, s1 = offs[b], offs[b+1]
            # internal T_s
            for i in range(s0, s1):
                for j in range(i + 1, s1):
                    H[i, j] = 1
            # cross b -> b+1
            t0, t1 = offs[(b+1)%4], offs[(b+1)%4 + 1]
            H[s0:s1, t0:t1] = 1
        assert np.trace(H @ H @ H) == 0
        m_eul, d_n2, d_nn1, A = max_eulerian_subgraph_density(H)
        N2 = ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)
        snc_diff = int(A.sum() - N2.sum())
        print(f"  C4{sizes} n={n:2d}: max Eul |A|={m_eul:4d} | |A|/n^2={d_n2:.5f} | |A|/(n(n-1))={d_nn1:.5f} | sum(d+-d++)={snc_diff:+d}")

    # ALSO TEST: vertex-weighted circulation! Maximize x^T A x over x in Delta_n, (A - A^T)x = 0 on C4[T_4, ...]
    # Wait: even simpler! In C_4[T_k, T_k, T_k, T_k], we ALREADY got exact max Eulerian subgraph!
    # What about NON-TF: take K_n (tournament T_n) + small return? Wait: test C_3[T_k, T_k, T_k]!
    print("\n--- Testing NON-TF C_3[T_k, T_k, T_k] & C_3[T_a, T_b, T_c] max Eulerian subgraph ---")
    for name, sizes in [("C3(8,8,8)", (8, 8, 8)), ("C3(12,6,6)", (12, 6, 6)), ("C3(12,12,4)", (12, 12, 4))]:
        n = sum(sizes)
        H = np.zeros((n, n), dtype=int)
        offs = [0]
        for s in sizes: offs.append(offs[-1] + s)
        for b in range(3):
            s0, s1 = offs[b], offs[b+1]
            for i in range(s0, s1):
                for j in range(i + 1, s1): H[i, j] = 1
            t0, t1 = offs[(b+1)%3], offs[(b+1)%3 + 1]
            H[s0:s1, t0:t1] = 1
        m_eul, d_n2, d_nn1, A = max_eulerian_subgraph_density(H)
        N2 = ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)
        snc_diff = int(A.sum() - N2.sum())
        print(f"  {name:<14} n={n:2d}: max Eul |A|={m_eul:4d} | |A|/n^2={d_n2:.5f} | sum(d+-d++)={snc_diff:+d}")


if __name__ == "__main__":
    run()
